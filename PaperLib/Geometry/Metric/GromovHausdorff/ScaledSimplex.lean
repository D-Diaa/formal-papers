module

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Irreducible Correspondences and Scaled Simplexes

This module develops two foundational constructions for Gromov–Hausdorff geometry:

1. **Irreducible metric correspondences (`PaperLib.Metric.IsIrreducibleCorrespondence`)**: minimal
   binary relations $R \subseteq X \times Y$ that are left-total and right-total. Using a
   constructive star-forest pruning argument
   (`PaperLib.Metric.exists_isIrreducibleCorrespondence_subset`), every metric correspondence
   contains an irreducible correspondence, yielding the irreducible realization of both
   `Metric.correspondenceEGHDist` and `GromovHausdorff.ghDist`.
2. **Scaled equidistant simplexes (`PaperLib.Metric.ScaledSimplex`,
   `PaperLib.Metric.FinSimplex`)**: the canonical equidistant pseudometric space
   $\lambda \Delta_\alpha$ on a type $\alpha$ with off-diagonal distance $\max\{\lambda, 0\}$ (a
   metric space whenever `0 < lam`, and a compact metric space for finite $\alpha$), together with
   its exact distance, equivalence, and diameter API.

## Main definitions

- `PaperLib.Metric.IsIrreducibleCorrespondence`: minimal left- and right-total binary relations.
- `PaperLib.Metric.ScaledSimplex`, `PaperLib.Metric.ScaledSimplex.equiv`,
  `PaperLib.Metric.ScaledSimplex.isometryEquivOfEquiv`, `PaperLib.Metric.FinSimplex`: scaled
  equidistant simplexes and their canonical bijections and isometries.

## Main results

- `PaperLib.Metric.isIrreducibleCorrespondence_def`,
  `PaperLib.Metric.isIrreducibleCorrespondence_iff`,
  `PaperLib.Metric.IsIrreducibleCorrespondence.isCorrespondence`,
  `PaperLib.Metric.IsIrreducibleCorrespondence.eq_of_subset`,
  `PaperLib.Metric.IsIrreducibleCorrespondence.inv`,
  `PaperLib.Metric.isIrreducibleCorrespondence_diagonal`,
  `PaperLib.Metric.isIrreducibleCorrespondence_iff_forall_mem`.
- `PaperLib.Metric.exists_isIrreducibleCorrespondence_subset`,
  `PaperLib.Metric.correspondenceEGHDist_eq_iInf_irreducible`,
  `PaperLib.GromovHausdorff.ghDist_eq_half_sInf_irreducible`.
- `PaperLib.Metric.ScaledSimplex.val_mk`, `PaperLib.Metric.ScaledSimplex.mk_val`,
  `PaperLib.Metric.ScaledSimplex.cardinalMk`, `PaperLib.Metric.ScaledSimplex.fintypeCard`,
  `PaperLib.Metric.ScaledSimplex.dist_eq_ite`, `PaperLib.Metric.ScaledSimplex.edist_eq_ite`,
  `PaperLib.Metric.ScaledSimplex.dist_self_eq`, `PaperLib.Metric.ScaledSimplex.dist_eq_of_ne`,
  `PaperLib.Metric.ScaledSimplex.dist_eq_of_ne_of_nonneg`,
  `PaperLib.Metric.ScaledSimplex.diam_univ_of_nontrivial`,
  `PaperLib.Metric.ScaledSimplex.diam_univ_eq`,
  `PaperLib.Metric.ScaledSimplex.diam_univ_of_subsingleton`,
  `PaperLib.Metric.cardinalMk_finSimplex`, `PaperLib.Metric.diam_univ_finSimplex`.

## References

- Dmitri Burago, Yuri Burago, and Sergei Ivanov, *A Course in Metric Geometry*, Graduate Studies
  in Mathematics 33, American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/033`.
- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*,
  Grundlehren der mathematischen Wissenschaften 319, Springer, Berlin, 1999,
  `doi:10.1007/978-3-662-12494-9`.
- Facundo Mémoli, *Gromov–Wasserstein Distances and the Metric Approach to Object Matching*,
  Foundations of Computational Mathematics 11 (2011), 417–487, `doi:10.1007/s10208-011-9093-5`.
- Jeff Kahn and Gil Kalai, *A counterexample to Borsuk's conjecture*, Bulletin of the American
  Mathematical Society 29 (1993), 60–62, `doi:10.1090/s0273-0979-1993-00398-7`.
-/

public section

open Set
open scoped Cardinal ENNReal

namespace PaperLib.Metric

open _root_.Metric

/-! ### Irreducible Correspondences -/

section IrreducibleCorrespondence

/-- A relation $R \subseteq X \times Y$ is an *irreducible correspondence* if it is a metric
correspondence and has no proper sub-correspondence. -/
def IsIrreducibleCorrespondence {X Y : Type*} (R : Set (X × Y)) : Prop :=
  IsCorrespondence R ∧ ∀ S : Set (X × Y), IsCorrespondence S → S ⊆ R → S = R

/-- Equational unfolding of `PaperLib.Metric.IsIrreducibleCorrespondence`. -/
theorem isIrreducibleCorrespondence_def {X Y : Type*} (R : Set (X × Y)) :
    IsIrreducibleCorrespondence R =
      (IsCorrespondence R ∧ ∀ S : Set (X × Y), IsCorrespondence S → S ⊆ R → S = R) := by
  rfl

/-- Logical characterization of `PaperLib.Metric.IsIrreducibleCorrespondence`. -/
@[grind =]
theorem isIrreducibleCorrespondence_iff {X Y : Type*} {R : Set (X × Y)} :
    IsIrreducibleCorrespondence R ↔
      IsCorrespondence R ∧ ∀ S : Set (X × Y), IsCorrespondence S → S ⊆ R → S = R := by
  exact Iff.rfl

/-- Every irreducible correspondence is in particular a metric correspondence. -/
theorem IsIrreducibleCorrespondence.isCorrespondence {X Y : Type*} {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) : IsCorrespondence R :=
  hR.1

/-- Any sub-correspondence of an irreducible correspondence coincides with it. -/
theorem IsIrreducibleCorrespondence.eq_of_subset {X Y : Type*} {R S : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) (hS : IsCorrespondence S) (hSR : S ⊆ R) : S = R :=
  hR.2 S hS hSR

/-- Relational inversion preserves irreducibility of correspondences. -/
theorem IsIrreducibleCorrespondence.inv {X Y : Type*} {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) : IsIrreducibleCorrespondence (SetRel.inv R) := by
  refine ⟨hR.isCorrespondence.inv, fun S hS hSR ↦ ?_⟩
  have hinvS : IsCorrespondence (SetRel.inv S) := hS.inv
  have hsub : SetRel.inv S ⊆ R := fun _ hxy ↦ hSR hxy
  have heq := hR.eq_of_subset hinvS hsub
  simpa only [SetRel.inv_inv] using congrArg SetRel.inv heq

/-- Pointwise degree-$1$ characterization of irreducible correspondences: a correspondence $R$ is
irreducible if and only if for every $(x, y) \in R$, either $y$ is the unique $R$-partner of $x$ or
$x$ is the unique $R$-partner of $y$. -/
theorem isIrreducibleCorrespondence_iff_forall_mem {X Y : Type*} {R : Set (X × Y)} :
    IsIrreducibleCorrespondence R ↔
      IsCorrespondence R ∧
        ∀ x : X, ∀ y : Y, (x, y) ∈ R →
          (∀ y' : Y, (x, y') ∈ R → y' = y) ∨ (∀ x' : X, (x', y) ∈ R → x' = x) := by
  classical
  refine ⟨fun hR ↦ ⟨hR.isCorrespondence, fun x y hxy ↦ ?_⟩,
    fun ⟨hR, hdeg⟩ ↦ ⟨hR, fun S hS hSR ↦ ?_⟩⟩
  · by_contra hnot
    rw [not_or] at hnot
    push Not at hnot
    rcases hnot with ⟨⟨y', hxy', hy'ne⟩, ⟨x', hx'y, hx'ne⟩⟩
    let S : Set (X × Y) := R \ {(x, y)}
    have hS : IsCorrespondence S := by
      refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · rcases eq_or_ne a x with rfl | hax
        · exact ⟨y', hxy', fun h ↦ hy'ne (Prod.ext_iff.mp h).2⟩
        · obtain ⟨b, hab⟩ := hR.isCorrespondence.exists_right a
          exact ⟨b, hab, fun h ↦ hax (Prod.ext_iff.mp h).1⟩
      · rcases eq_or_ne b y with rfl | hby
        · exact ⟨x', hx'y, fun h ↦ hx'ne (Prod.ext_iff.mp h).1⟩
        · obtain ⟨a, hab⟩ := hR.isCorrespondence.exists_left b
          exact ⟨a, hab, fun h ↦ hby (Prod.ext_iff.mp h).2⟩
    have heq := hR.eq_of_subset hS Set.sdiff_subset
    have hmem : (x, y) ∈ S := heq ▸ hxy
    exact hmem.2 rfl
  · refine Subset.antisymm hSR fun ⟨x, y⟩ hxy ↦ ?_
    rcases hdeg x y hxy with hyuniq | hxuniq
    · obtain ⟨y', hxy'⟩ := hS.exists_right x
      rwa [← hyuniq y' (hSR hxy')]
    · obtain ⟨x', hx'y⟩ := hS.exists_left y
      rwa [← hxuniq x' (hSR hx'y)]

/-- The diagonal relation on any type $X$ is an irreducible correspondence. -/
theorem isIrreducibleCorrespondence_diagonal {X : Type*} :
    IsIrreducibleCorrespondence (Set.diagonal X) := by
  refine isIrreducibleCorrespondence_iff_forall_mem.mpr ⟨isCorrespondence_diagonal, ?_⟩
  intro x y hxy
  obtain rfl : x = y := hxy
  exact Or.inl fun y' hy' ↦ hy'.symm

/-- Every metric correspondence $R \subseteq X \times Y$ contains an irreducible sub-correspondence
$R_0 \subseteq R$, constructed as a disjoint union of bipartite stars. -/
theorem exists_isIrreducibleCorrespondence_subset {X Y : Type*} {R : Set (X × Y)}
    (hR : IsCorrespondence R) :
    ∃ R₀ ⊆ R, IsIrreducibleCorrespondence R₀ := by
  classical
  let f : X → Y := fun x ↦ (hR.exists_right x).choose
  have hf : ∀ x : X, (x, f x) ∈ R := fun x ↦ (hR.exists_right x).choose_spec
  let g : Y → X := fun y ↦ (hR.exists_left y).choose
  have hg : ∀ y : Y, (g y, y) ∈ R := fun y ↦ (hR.exists_left y).choose_spec
  let G : Set X := {x : X | ∃ y : Y, y ∉ Set.range f ∧ g y = x}
  let h : ∀ y : Y, y ∈ Set.range f → X := fun _ hy ↦ hy.choose
  have hh : ∀ (y : Y) (hy : y ∈ Set.range f), f (h y hy) = y := fun _ hy ↦ hy.choose_spec
  let R₁ : Set (X × Y) := {p | p.2 ∉ Set.range f ∧ p.1 = g p.2}
  let R₂ : Set (X × Y) := {p | p.1 ∉ G ∧ p.2 = f p.1}
  let R₃ : Set (X × Y) :=
    {p | ∃ hy : p.2 ∈ Set.range f, (∀ x : X, f x = p.2 → x ∈ G) ∧ p.1 = h p.2 hy}
  let R₀ : Set (X × Y) := R₁ ∪ R₂ ∪ R₃
  refine ⟨R₀, ?_, isIrreducibleCorrespondence_iff_forall_mem.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨x, y⟩ hp
    rcases hp with (⟨hyf, hx⟩ | ⟨hxG, hy⟩) | ⟨hyf, -, hx⟩
    · dsimp only at hyf hx
      simpa only [hx] using hg y
    · dsimp only at hxG hy
      simpa only [hy] using hf x
    · dsimp only at hyf hx
      simpa only [hx, hh y hyf] using hf (h y hyf)
  · intro x
    by_cases hxG : x ∈ G
    · obtain ⟨y, hyf, rfl⟩ := hxG
      exact ⟨y, Or.inl (Or.inl ⟨hyf, rfl⟩)⟩
    · exact ⟨f x, Or.inl (Or.inr ⟨hxG, rfl⟩)⟩
  · intro y
    by_cases hyf : y ∈ Set.range f
    · by_cases hall : ∀ x : X, f x = y → x ∈ G
      · exact ⟨h y hyf, Or.inr ⟨hyf, hall, rfl⟩⟩
      · push Not at hall
        obtain ⟨x, hfx, hxG⟩ := hall
        exact ⟨x, Or.inl (Or.inr ⟨hxG, hfx.symm⟩)⟩
    · exact ⟨g y, Or.inl (Or.inl ⟨hyf, rfl⟩)⟩
  · rintro x y ((⟨hyf, hx⟩ | ⟨hxG, hy⟩) | ⟨hyf, hall, hx⟩)
    · dsimp only at hyf hx
      refine Or.inr fun x' hx' ↦ ?_
      rcases hx' with (⟨-, hx'g⟩ | ⟨-, hyfx'⟩) | ⟨hyf', -, -⟩
      · exact hx'g.trans hx.symm
      · exact (hyf ⟨x', hyfx'.symm⟩).elim
      · exact (hyf hyf').elim
    · dsimp only at hxG hy
      refine Or.inl fun y' hy' ↦ ?_
      rcases hy' with (⟨hy'f, hxg⟩ | ⟨-, hy'fx⟩) | ⟨hy'f, hall', hxh⟩
      · exact (hxG ⟨y', hy'f, hxg.symm⟩).elim
      · exact hy'fx.trans hy.symm
      · exact (hxG ⟨y', by
          have hsub : ∀ z : X, f z = y' → z ∈ G := hall'
          exact absurd (hsub (h y' hy'f) (hh y' hy'f)) (hxh ▸ hxG)⟩).elim
    · dsimp only at hyf hx
      refine Or.inr fun x' hx' ↦ ?_
      rcases hx' with (⟨hyf', -⟩ | ⟨hx'G, hyfx'⟩) | ⟨hyf', -, hx'h⟩
      · exact (hyf' hyf).elim
      · exact (hx'G (hall x' hyfx'.symm)).elim
      · exact hx'h.trans hx.symm

/-- Extended correspondence Gromov–Hausdorff distance equals half the infimum of extended
distortion over all irreducible correspondences between `X` and `Y`. -/
theorem correspondenceEGHDist_eq_iInf_irreducible (X Y : Type*)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    correspondenceEGHDist X Y =
      (⨅ (R : Set (X × Y)) (_ : IsIrreducibleCorrespondence R), edistortion R) / 2 := by
  rw [correspondenceEGHDist_def]
  congr 1
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun R hR ↦ iInf₂_le R hR.isCorrespondence
  · refine le_iInf₂ fun R hR ↦ ?_
    obtain ⟨R₀, hR₀_sub, hR₀⟩ := exists_isIrreducibleCorrespondence_subset hR
    exact iInf₂_le_of_le R₀ hR₀ (edistortion_mono hR₀_sub)

end IrreducibleCorrespondence

/-! ### Scaled Equidistant Simplexes -/

/-- The $\lambda$-scaled equidistant simplex on a type $\alpha$: a copy of $\alpha$ endowed with the
pseudometric $d(x, y) = \max\{\lambda, 0\}$ for $x \ne y$ and $0$ for $x = y$. -/
@[ext]
structure ScaledSimplex (α : Type*) (lam : ℝ) where
  /-- The underlying vertex in $\alpha$. -/
  val : α

namespace ScaledSimplex

section Basic

variable {α β : Type*} {lam : ℝ}

/-- Canonical bijection between `ScaledSimplex α lam` and `α`. -/
def equiv (α : Type*) (lam : ℝ) : ScaledSimplex α lam ≃ α where
  toFun := ScaledSimplex.val
  invFun := ScaledSimplex.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (x : ScaledSimplex α lam) : equiv α lam x = x.val := by
  rfl

@[simp]
theorem equiv_symm_apply (a : α) : (equiv α lam).symm a = ⟨a⟩ := by
  rfl

@[simp]
theorem val_mk (a : α) : (⟨a⟩ : ScaledSimplex α lam).val = a :=
  rfl

@[simp]
theorem mk_val (x : ScaledSimplex α lam) : (⟨x.val⟩ : ScaledSimplex α lam) = x :=
  rfl

/-- Cardinality invariance of `ScaledSimplex`. -/
@[simp]
theorem cardinalMk (α : Type*) (lam : ℝ) : #(ScaledSimplex α lam) = #α :=
  (equiv α lam).cardinal_eq

/-- Decidable equality on `ScaledSimplex α lam` transferred from `α`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (ScaledSimplex α lam) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ScaledSimplex.ext_iff.symm

/-- `Fintype` structure on `ScaledSimplex α lam` transferred from `α`. -/
instance instFintype [Fintype α] : Fintype (ScaledSimplex α lam) :=
  Fintype.ofEquiv α (equiv α lam).symm

/-- Fintype cardinality of `ScaledSimplex α lam` coincides with that of `α`. -/
@[simp]
theorem fintypeCard [Fintype α] : Fintype.card (ScaledSimplex α lam) = Fintype.card α :=
  Fintype.card_congr (equiv α lam)

/-- Finiteness of `ScaledSimplex α lam` transferred from `α`. -/
instance instFinite [Finite α] : Finite (ScaledSimplex α lam) :=
  Finite.of_equiv α (equiv α lam).symm

/-- Nonemptiness of `ScaledSimplex α lam` transferred from `α`. -/
instance instNonempty [Nonempty α] : Nonempty (ScaledSimplex α lam) :=
  ⟨⟨Classical.arbitrary α⟩⟩

/-- Subsingleton property of `ScaledSimplex α lam` transferred from `α`. -/
instance instSubsingleton [Subsingleton α] : Subsingleton (ScaledSimplex α lam) :=
  ⟨fun x y ↦ ScaledSimplex.ext (Subsingleton.elim x.val y.val)⟩

/-- Nontriviality of `ScaledSimplex α lam` transferred from `α`. -/
instance instNontrivial [Nontrivial α] : Nontrivial (ScaledSimplex α lam) :=
  (equiv α lam).symm.injective.nontrivial

end Basic

section MetricStructure

/-- Unconditional equidistant pseudometric structure on `ScaledSimplex α lam`, assigning distance
`0` on the diagonal and `max lam 0` off the diagonal. -/
noncomputable instance instPseudoMetricSpace (α : Type*) (lam : ℝ) :
    PseudoMetricSpace (ScaledSimplex α lam) where
  dist x y := @ite ℝ (x = y) (Classical.propDecidable _) 0 (max lam 0)
  dist_self x := by classical simp
  dist_comm x y := by
    classical
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    classical
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      split_ifs <;> positivity
    · by_cases hxy : x = y
      · subst hxy
        simp [hxz]
      · simp only [hxz, hxy, ↓reduceIte]
        split_ifs
        · rw [add_zero]
        · exact le_add_of_nonneg_right (le_max_right lam 0)

/-- When `0 < lam`, `ScaledSimplex α lam` is a genuine metric space extending
`ScaledSimplex.instPseudoMetricSpace`. -/
noncomputable instance instMetricSpace (α : Type*) (lam : ℝ) [Fact (0 < lam)] :
    MetricSpace (ScaledSimplex α lam) where
  toPseudoMetricSpace := instPseudoMetricSpace α lam
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have hlam : 0 < lam := Fact.out
    change @ite ℝ (x = y) (Classical.propDecidable _) 0 (max lam 0) = 0 at h
    rw [ite_eq_right hne, max_eq_left hlam.le] at h
    linarith

/-- Every `ScaledSimplex α lam` is unconditionally a bounded pseudometric space. -/
instance instBoundedSpace (α : Type*) (lam : ℝ) : BoundedSpace (ScaledSimplex α lam) := by
  refine _root_.Metric.boundedSpace_iff.mpr ⟨max lam 0, fun a b ↦ ?_⟩
  change @ite ℝ (a = b) (Classical.propDecidable _) 0 (max lam 0) ≤ max lam 0
  split_ifs
  · exact le_max_right lam 0
  · exact le_rfl

/-- Every finite `ScaledSimplex α lam` is compact. -/
instance instCompactSpace (α : Type*) (lam : ℝ) [Finite α] :
    CompactSpace (ScaledSimplex α lam) :=
  Finite.compactSpace

variable {α β : Type*} {lam : ℝ}

/-- `if`-then-else evaluation of `dist` on `ScaledSimplex α lam`. -/
theorem dist_eq_ite (x y : ScaledSimplex α lam) [Decidable (x = y)] :
    dist x y = if x = y then 0 else max lam 0 := by
  change @ite ℝ (x = y) (Classical.propDecidable _) 0 (max lam 0) = if x = y then 0 else max lam 0
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- `if`-then-else evaluation of `edist` on `ScaledSimplex α lam`. -/
theorem edist_eq_ite (x y : ScaledSimplex α lam) [Decidable (x = y)] :
    edist x y = if x = y then 0 else ENNReal.ofReal (max lam 0) := by
  rw [edist_dist, dist_eq_ite]
  split_ifs <;> simp

/-- Distance from a point of `ScaledSimplex α lam` to itself vanishes. -/
theorem dist_self_eq (x : ScaledSimplex α lam) : dist x x = 0 :=
  dist_self x

/-- Distance between distinct points of `ScaledSimplex α lam` equals `max lam 0`. -/
theorem dist_eq_of_ne {x y : ScaledSimplex α lam} (h : x ≠ y) : dist x y = max lam 0 := by
  classical
  rw [dist_eq_ite, ite_eq_right h]

/-- Distance between distinct points of `ScaledSimplex α lam` equals `lam` when `0 ≤ lam`. -/
theorem dist_eq_of_ne_of_nonneg {x y : ScaledSimplex α lam} (h : x ≠ y) (hlam : 0 ≤ lam) :
    dist x y = lam := by
  rw [dist_eq_of_ne h, max_eq_left hlam]

/-- An equivalence of index types induces an isometry equivalence between scaled simplexes. -/
noncomputable def isometryEquivOfEquiv (e : α ≃ β) (lam : ℝ) :
    ScaledSimplex α lam ≃ᵢ ScaledSimplex β lam where
  toEquiv := (equiv α lam).trans (e.trans (equiv β lam).symm)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    by_cases h : x = y
    · subst h
      rw [dist_self, dist_self]
    · change dist (⟨e x.val⟩ : ScaledSimplex β lam) ⟨e y.val⟩ = dist x y
      rw [dist_eq_of_ne, dist_eq_of_ne h]
      intro heq
      exact h (ScaledSimplex.ext (e.injective (ScaledSimplex.mk.inj heq)))

@[simp]
theorem isometryEquivOfEquiv_apply (e : α ≃ β) (lam : ℝ) (x : ScaledSimplex α lam) :
    isometryEquivOfEquiv e lam x = ⟨e x.val⟩ := by
  rfl

@[simp]
theorem isometryEquivOfEquiv_symm_apply (e : α ≃ β) (lam : ℝ) (y : ScaledSimplex β lam) :
    (isometryEquivOfEquiv e lam).symm y = ⟨e.symm y.val⟩ := by
  rfl

/-- Diameter of a nontrivial scaled simplex equals `max lam 0`. -/
theorem diam_univ_of_nontrivial [Nontrivial α] (lam : ℝ) :
    diam (Set.univ : Set (ScaledSimplex α lam)) = max lam 0 := by
  refine le_antisymm (diam_le_of_forall_dist_le (le_max_right lam 0) fun x _ y _ ↦ ?_) ?_
  · classical
    rw [dist_eq_ite]
    split_ifs
    · exact le_max_right lam 0
    · exact le_rfl
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne (ScaledSimplex α lam)
    rw [← dist_eq_of_ne hxy]
    exact dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ x) (Set.mem_univ y)

/-- Diameter of a nontrivial scaled simplex with `0 ≤ lam` equals `lam`. -/
theorem diam_univ_eq [Nontrivial α] {lam : ℝ} (hlam : 0 ≤ lam) :
    diam (Set.univ : Set (ScaledSimplex α lam)) = lam := by
  rw [diam_univ_of_nontrivial, max_eq_left hlam]

/-- Diameter of a subsingleton scaled simplex is zero. -/
theorem diam_univ_of_subsingleton [Subsingleton α] (lam : ℝ) :
    diam (Set.univ : Set (ScaledSimplex α lam)) = 0 :=
  diam_subsingleton Set.subsingleton_univ

end MetricStructure

end ScaledSimplex

/-- The finite $\lambda$-scaled $m$-vertex equidistant simplex $\lambda \Delta_m$. -/
abbrev FinSimplex (m : ℕ) (lam : ℝ) := ScaledSimplex (Fin m) lam

/-- Cardinality of `FinSimplex m lam` equals `(m : Cardinal)`. -/
theorem cardinalMk_finSimplex (m : ℕ) (lam : ℝ) : #(FinSimplex m lam) = (m : Cardinal) := by
  simp

/-- Diameter of the finite scaled simplex `FinSimplex m lam`. -/
@[simp]
theorem diam_univ_finSimplex (m : ℕ) (lam : ℝ) :
    diam (Set.univ : Set (FinSimplex m lam)) = if 2 ≤ m then max lam 0 else 0 := by
  split_ifs with hm
  · have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
    exact ScaledSimplex.diam_univ_of_nontrivial lam
  · have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact ScaledSimplex.diam_univ_of_subsingleton lam

end PaperLib.Metric

namespace PaperLib.GromovHausdorff

open _root_.GromovHausdorff

/-- Burago–Burago–Ivanov irreducible correspondence realization: on nonempty compact metric spaces
$X$ and $Y$, the Gromov–Hausdorff distance equals half the infimum of real distortion over all
irreducible correspondences $R \subseteq X \times Y$. -/
theorem ghDist_eq_half_sInf_irreducible {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y =
      (1 / 2) *
        sInf (_root_.Metric.distortion ''
          {R : Set (X × Y) | PaperLib.Metric.IsIrreducibleCorrespondence R}) := by
  set S : Set ℝ :=
    _root_.Metric.distortion ''
      {R : Set (X × Y) | PaperLib.Metric.IsIrreducibleCorrespondence R}
  have huniv : _root_.Metric.IsCorrespondence (Set.univ : Set (X × Y)) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary Y, Set.mem_univ _⟩,
      fun _ ↦ ⟨Classical.arbitrary X, Set.mem_univ _⟩⟩
  obtain ⟨R₁, -, hR₁⟩ := PaperLib.Metric.exists_isIrreducibleCorrespondence_subset huniv
  have hS_ne : S.Nonempty := ⟨_root_.Metric.distortion R₁, R₁, hR₁, rfl⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨R, -, rfl⟩; exact _root_.Metric.distortion_nonneg R⟩
  refine le_antisymm ?_ ?_
  · have hle : 2 * ghDist X Y ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨R, hR, rfl⟩
      linarith [ghDist_le_half_distortion hR.isCorrespondence]
    linarith
  · obtain ⟨R₀, hR₀_sub, hR₀⟩ :=
      PaperLib.Metric.exists_isIrreducibleCorrespondence_subset
        (isCorrespondence_optimalCorrespondence X Y)
    have hdis_le : _root_.Metric.distortion R₀ ≤ 2 * ghDist X Y := by
      rw [← distortion_optimalCorrespondence X Y, _root_.Metric.distortion_def,
        _root_.Metric.distortion_def]
      exact ENNReal.toReal_mono
        (_root_.Metric.edistortion_ne_top_of_compactSpace (optimalCorrespondence X Y))
        (_root_.Metric.edistortion_mono hR₀_sub)
    have hinf_le : sInf S ≤ _root_.Metric.distortion R₀ := csInf_le hS_bdd ⟨R₀, hR₀, rfl⟩
    linarith

end PaperLib.GromovHausdorff
