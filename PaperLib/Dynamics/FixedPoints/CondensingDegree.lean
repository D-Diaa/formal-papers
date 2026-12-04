module

public import PaperLib.Dynamics.FixedPoints.KuratowskiMeasure
public import PaperLib.Dynamics.FixedPoints.RealDegree

/-!
# Nussbaum–Sadovskii Condensing Topological Degree and Schaefer Continuation

This module formalizes the Nussbaum–Sadovskii topological degree (`Dynamics.CondensingDegreeTheory`)
for condensing perturbations $I - f$ on bounded open subsets of real normed vector spaces, proves
its fundamental derived properties (Kronecker zero/fixed-point existence, contrapositive vanishing,
empty-domain vanishing, excision, straight-line homotopy invariance, boundary determination, the
Leray–Schauder / Schaefer radial continuation principle, and Sadovskii's closed-ball fixed-point
consequence), constructs the canonical bridge from `Dynamics.BrouwerDegreeTheory`, and provides
concrete examples on `ℝ` and `ℕ →ᵇ ℝ`.

## Main declarations

- `Dynamics.IsCondensingAdmissible`, `Dynamics.IsCondensingHomotopy`, `Dynamics.IsCondensingDegree`,
  `Dynamics.CondensingDegreeTheory`, `Dynamics.condensingDegree`: admissible condensing pairs,
  collective condensing homotopies, characteristic predicate and typeclass, and canonical
  Nussbaum–Sadovskii topological degree `condensingDegree f U`.
- `Dynamics.condensingDegree_excision`, `Dynamics.isCondensingHomotopy_linearHomotopy`,
  `Dynamics.condensingDegree_eq_of_linearHomotopy_ne`,
  `Dynamics.condensingDegree_eq_of_eqOn_frontier`: excision, straight-line condensing homotopy
  invariance, and boundary determination.
- `Dynamics.exists_fixedPoint_of_leraySchauder_boundary`,
  `Dynamics.exists_fixedPoint_closedBall_of_isCondensingOn`: Leray–Schauder / Schaefer radial
  continuation and Sadovskii's closed-ball fixed-point theorem under `CondensingDegreeTheory`.
- `Dynamics.isCondensingDegree_brouwerDegreeZero_id_sub`,
  `Dynamics.instCondensingDegreeTheoryOfBrouwer`,
  `Dynamics.condensingDegree_eq_brouwerDegreeZero_id_sub`,
  `Dynamics.condensingDegree_real_halving_Ioo`: canonical lift from `BrouwerDegreeTheory` and
  concrete evaluation on `ℝ`.
-/

public section

namespace Dynamics

section CondensingAdmissibility

variable {E : Type*} [NormedAddCommGroup E]

/-- Let `E` be a normed additive commutative group. A pair `(f, U)` consisting of a map `f : E → E`
and a subset `U : Set E` is an admissible condensing pair (`IsCondensingAdmissible`) if `U` is open
and bounded, `f` is continuous and condensing on `closure U`, and `f` is fixed-point-free on
`frontier U`. -/
@[expose]
def IsCondensingAdmissible (f : E → E) (U : Set E) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧
    IsCondensingOn f (closure U) ∧ ∀ x ∈ frontier U, f x ≠ x

/-- Definitional equality for `Dynamics.IsCondensingAdmissible`. -/
theorem isCondensingAdmissible_def (f : E → E) (U : Set E) :
    IsCondensingAdmissible f U =
      (IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧
        IsCondensingOn f (closure U) ∧ ∀ x ∈ frontier U, f x ≠ x) := rfl

/-- Characterization of `Dynamics.IsCondensingAdmissible` by its defining conjunction. -/
theorem isCondensingAdmissible_iff (f : E → E) (U : Set E) :
    IsCondensingAdmissible f U ↔
      IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧
        IsCondensingOn f (closure U) ∧ ∀ x ∈ frontier U, f x ≠ x := Iff.rfl

/-- Every admissible condensing pair `(f, U)` induces an admissible Brouwer pair `(id - f, U)` for
the perturbation field `x ↦ x - f x`. -/
theorem IsCondensingAdmissible.isAdmissiblePair_id_sub {f : E → E} {U : Set E}
    (hf : IsCondensingAdmissible f U) : IsAdmissiblePair (fun x ↦ x - f x) U := by
  rw [isAdmissiblePair_iff]
  refine ⟨hf.1, hf.2.1, continuousOn_id.sub hf.2.2.1, ?_⟩
  rintro ⟨x, hx, hsub⟩
  exact hf.2.2.2.2 x hx (sub_eq_zero.mp hsub).symm

/-- A homotopy `H : ℝ → E → E` is an admissible collective condensing homotopy
(`IsCondensingHomotopy`) on `U : Set E` if `U` is open and bounded, `Function.uncurry H` is
continuous on `Set.Icc 0 1 ×ˢ closure U`, the collective image of any bounded `b ⊆ closure U` across
`Set.Icc 0 1` is bounded and strictly decreases positive Kuratowski measure of noncompactness, and
`H t x ≠ x` for all `t ∈ Set.Icc 0 1` and `x ∈ frontier U`. -/
@[expose]
def IsCondensingHomotopy (H : ℝ → E → E) (U : Set E) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧
    ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) ∧
    (∀ b ⊆ closure U, Bornology.IsBounded b →
      Bornology.IsBounded (Function.uncurry H '' (Set.Icc 0 1 ×ˢ b)) ∧
        (0 < kuratowskiMeasure b →
          kuratowskiMeasure (Function.uncurry H '' (Set.Icc 0 1 ×ˢ b)) < kuratowskiMeasure b)) ∧
    ∀ t ∈ Set.Icc 0 1, ∀ x ∈ frontier U, H t x ≠ x

/-- Definitional equality for `Dynamics.IsCondensingHomotopy`. -/
theorem isCondensingHomotopy_def (H : ℝ → E → E) (U : Set E) :
    IsCondensingHomotopy H U =
      (IsOpen U ∧ Bornology.IsBounded U ∧
        ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) ∧
        (∀ b ⊆ closure U, Bornology.IsBounded b →
          Bornology.IsBounded (Function.uncurry H '' (Set.Icc 0 1 ×ˢ b)) ∧
            (0 < kuratowskiMeasure b →
              kuratowskiMeasure (Function.uncurry H '' (Set.Icc 0 1 ×ˢ b)) <
                kuratowskiMeasure b)) ∧
        ∀ t ∈ Set.Icc 0 1, ∀ x ∈ frontier U, H t x ≠ x) := rfl

/-- Characterization of `Dynamics.IsCondensingHomotopy` by its defining conjunction. -/
theorem isCondensingHomotopy_iff (H : ℝ → E → E) (U : Set E) :
    IsCondensingHomotopy H U ↔
      IsOpen U ∧ Bornology.IsBounded U ∧
        ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) ∧
        (∀ b ⊆ closure U, Bornology.IsBounded b →
          Bornology.IsBounded (Function.uncurry H '' (Set.Icc 0 1 ×ˢ b)) ∧
            (0 < kuratowskiMeasure b →
              kuratowskiMeasure (Function.uncurry H '' (Set.Icc 0 1 ×ˢ b)) <
                kuratowskiMeasure b)) ∧
        ∀ t ∈ Set.Icc 0 1, ∀ x ∈ frontier U, H t x ≠ x := Iff.rfl

/-- Characteristic predicate stating that `d : (E → E) → Set E → ℤ` satisfies the five axioms of a
Nussbaum–Sadovskii condensing topological degree on `E`. -/
@[expose]
def IsCondensingDegree (d : (E → E) → Set E → ℤ) : Prop :=
  (∀ {f g : E → E} {U : Set E}, Set.EqOn f g (closure U) → d f U = d g U) ∧
  (∀ {f : E → E} {U : Set E}, IsCondensingAdmissible f U → d f U ≠ 0 → ∃ x ∈ U, f x = x) ∧
  (∀ {U : Set E}, IsOpen U → Bornology.IsBounded U → (0 : E) ∈ U → d (fun _ ↦ 0) U = 1) ∧
  (∀ {f : E → E} {U U₁ U₂ : Set E},
    IsOpen U → Bornology.IsBounded U → ContinuousOn f (closure U) →
    IsCondensingOn f (closure U) → IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ →
    U₁ ⊆ U → U₂ ⊆ U → (∀ x ∈ closure U \ (U₁ ∪ U₂), f x ≠ x) →
    d f U = d f U₁ + d f U₂) ∧
  (∀ {H : ℝ → E → E} {U : Set E},
    IsCondensingHomotopy H U → ∀ t ∈ Set.Icc 0 1, d (H t) U = d (H 0) U)

/-- Definitional equality for `Dynamics.IsCondensingDegree`. -/
theorem isCondensingDegree_def (d : (E → E) → Set E → ℤ) :
    IsCondensingDegree d =
      ((∀ {f g : E → E} {U : Set E}, Set.EqOn f g (closure U) → d f U = d g U) ∧
      (∀ {f : E → E} {U : Set E}, IsCondensingAdmissible f U → d f U ≠ 0 → ∃ x ∈ U, f x = x) ∧
      (∀ {U : Set E}, IsOpen U → Bornology.IsBounded U → (0 : E) ∈ U → d (fun _ ↦ 0) U = 1) ∧
      (∀ {f : E → E} {U U₁ U₂ : Set E},
        IsOpen U → Bornology.IsBounded U → ContinuousOn f (closure U) →
        IsCondensingOn f (closure U) → IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ →
        U₁ ⊆ U → U₂ ⊆ U → (∀ x ∈ closure U \ (U₁ ∪ U₂), f x ≠ x) →
        d f U = d f U₁ + d f U₂) ∧
      (∀ {H : ℝ → E → E} {U : Set E},
        IsCondensingHomotopy H U → ∀ t ∈ Set.Icc 0 1, d (H t) U = d (H 0) U)) := rfl

/-- Characterization of `Dynamics.IsCondensingDegree` by its five defining axioms. -/
theorem isCondensingDegree_iff (d : (E → E) → Set E → ℤ) :
    IsCondensingDegree d ↔
      (∀ {f g : E → E} {U : Set E}, Set.EqOn f g (closure U) → d f U = d g U) ∧
      (∀ {f : E → E} {U : Set E}, IsCondensingAdmissible f U → d f U ≠ 0 → ∃ x ∈ U, f x = x) ∧
      (∀ {U : Set E}, IsOpen U → Bornology.IsBounded U → (0 : E) ∈ U → d (fun _ ↦ 0) U = 1) ∧
      (∀ {f : E → E} {U U₁ U₂ : Set E},
        IsOpen U → Bornology.IsBounded U → ContinuousOn f (closure U) →
        IsCondensingOn f (closure U) → IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ →
        U₁ ⊆ U → U₂ ⊆ U → (∀ x ∈ closure U \ (U₁ ∪ U₂), f x ≠ x) →
        d f U = d f U₁ + d f U₂) ∧
      (∀ {H : ℝ → E → E} {U : Set E},
        IsCondensingHomotopy H U → ∀ t ∈ Set.Icc 0 1, d (H t) U = d (H 0) U) := Iff.rfl

end CondensingAdmissibility

section NussbaumSadovskiiDegree

/-- Characteristic typeclass for a Nussbaum–Sadovskii topological degree theory
`deg (I - f, U, 0) : ℤ` for condensing perturbations of the identity on bounded open subsets of a
real normed vector space `E`. -/
@[ext]
class CondensingDegreeTheory (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Integer-valued Nussbaum–Sadovskii degree `deg f U : ℤ` associated with `I - f` on `U` at
  `0`. -/
  deg : (E → E) → Set E → ℤ
  /-- Closure congruence: `deg f U` depends on `f` only through its restriction to `closure U`. -/
  congr_closure : ∀ {f g : E → E} {U : Set E}, Set.EqOn f g (closure U) → deg f U = deg g U
  /-- Kronecker fixed-point property: if `(f, U)` is an admissible condensing pair with
  `deg f U ≠ 0`, then `f` admits a fixed point in `U`. -/
  exists_fixedPoint_of_deg_ne_zero : ∀ {f : E → E} {U : Set E},
    IsCondensingAdmissible f U → deg f U ≠ 0 → ∃ x ∈ U, f x = x
  /-- Normalization property: for the zero map `0` (representing `I - 0 = I`) on any bounded open
  set `U` containing `0`, `deg (fun _ ↦ 0) U = 1`. -/
  deg_zero : ∀ {U : Set E}, IsOpen U → Bornology.IsBounded U → (0 : E) ∈ U →
    deg (fun _ ↦ 0) U = 1
  /-- Domain additivity: for disjoint open subsets `U₁, U₂ ⊆ U` such that `f` has no fixed points
  in `closure U \ (U₁ ∪ U₂)`, `deg f U = deg f U₁ + deg f U₂`. -/
  deg_add_of_disjoint : ∀ {f : E → E} {U U₁ U₂ : Set E},
    IsOpen U → Bornology.IsBounded U → ContinuousOn f (closure U) →
    IsCondensingOn f (closure U) → IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ →
    U₁ ⊆ U → U₂ ⊆ U → (∀ x ∈ closure U \ (U₁ ∪ U₂), f x ≠ x) →
    deg f U = deg f U₁ + deg f U₂
  /-- Collective condensing homotopy invariance: along any admissible collective condensing
  homotopy `H` on `U`, `deg (H t) U = deg (H 0) U` for all `t ∈ Set.Icc 0 1`. -/
  deg_homotopy_invariant : ∀ {H : ℝ → E → E} {U : Set E},
    IsCondensingHomotopy H U → ∀ t ∈ Set.Icc 0 1, deg (H t) U = deg (H 0) U

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical Nussbaum–Sadovskii topological degree `condensingDegree f U : ℤ` of the condensing
perturbation `I - f` on `U` at `0`. -/
@[expose]
def condensingDegree [CondensingDegreeTheory E] (f : E → E) (U : Set E) : ℤ :=
  CondensingDegreeTheory.deg f U

/-- Definitional equation expressing `condensingDegree` as `CondensingDegreeTheory.deg`. -/
theorem condensingDegree_def [CondensingDegreeTheory E] (f : E → E) (U : Set E) :
    condensingDegree f U = CondensingDegreeTheory.deg f U := rfl

namespace CondensingDegreeTheory

/-- The degree functional of any `CondensingDegreeTheory E` instance satisfies
`IsCondensingDegree`. -/
theorem isCondensingDegree_deg [CondensingDegreeTheory E] : IsCondensingDegree (deg (E := E)) :=
  ⟨congr_closure, exists_fixedPoint_of_deg_ne_zero, deg_zero, deg_add_of_disjoint,
    deg_homotopy_invariant⟩

/-- Construct a `CondensingDegreeTheory E` instance from a functional `d` satisfying
`IsCondensingDegree d`. -/
@[expose, instance_reducible]
def ofIsCondensingDegree {d : (E → E) → Set E → ℤ} (hd : IsCondensingDegree d) :
    CondensingDegreeTheory E where
  deg := d
  congr_closure := hd.1
  exists_fixedPoint_of_deg_ne_zero := hd.2.1
  deg_zero := hd.2.2.1
  deg_add_of_disjoint := hd.2.2.2.1
  deg_homotopy_invariant := hd.2.2.2.2

/-- The degree field of `ofIsCondensingDegree hd` is `d`. -/
@[simp]
theorem ofIsCondensingDegree_deg {d : (E → E) → Set E → ℤ} (hd : IsCondensingDegree d) :
    (ofIsCondensingDegree hd).deg = d := rfl

end CondensingDegreeTheory

/-- Closure congruence of `condensingDegree`. -/
theorem condensingDegree_congr_closure [CondensingDegreeTheory E] {f g : E → E} {U : Set E}
    (h : Set.EqOn f g (closure U)) : condensingDegree f U = condensingDegree g U :=
  CondensingDegreeTheory.congr_closure h

/-- Normalization of `condensingDegree`: on any bounded open set `U` containing `0`, the zero map
has degree `1`. -/
theorem condensingDegree_zero_of_mem [CondensingDegreeTheory E] {U : Set E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (h0 : (0 : E) ∈ U) :
    condensingDegree (fun _ ↦ 0) U = 1 :=
  CondensingDegreeTheory.deg_zero hU_open hU_bdd h0

/-- Kronecker fixed-point existence theorem for the Nussbaum–Sadovskii condensing degree: if
`(f, U)` is an admissible condensing pair with `condensingDegree f U ≠ 0`, then `f` has a fixed
point in `U`. -/
theorem exists_mem_and_fixedPoint_of_condensingDegree_ne_zero [CondensingDegreeTheory E]
    {f : E → E} {U : Set E} (hf : IsCondensingAdmissible f U)
    (hdeg : condensingDegree f U ≠ 0) : ∃ x ∈ U, f x = x :=
  CondensingDegreeTheory.exists_fixedPoint_of_deg_ne_zero hf hdeg

/-- Kronecker zero-existence form for condensing perturbations `I - f`: if `(f, U)` is an
admissible condensing pair with `condensingDegree f U ≠ 0`, then there exists `x ∈ U` such that
`x - f x = 0`. -/
theorem exists_mem_and_sub_eq_zero_of_condensingDegree_ne_zero [CondensingDegreeTheory E]
    {f : E → E} {U : Set E} (hf : IsCondensingAdmissible f U)
    (hdeg : condensingDegree f U ≠ 0) : ∃ x ∈ U, x - f x = 0 := by
  rcases exists_mem_and_fixedPoint_of_condensingDegree_ne_zero hf hdeg with ⟨x, hxU, hfx⟩
  exact ⟨x, hxU, sub_eq_zero.mpr hfx.symm⟩

/-- Contrapositive vanishing: if an admissible condensing pair `(f, U)` has no fixed points in `U`,
then `condensingDegree f U = 0`. -/
theorem condensingDegree_eq_zero_of_forall_ne [CondensingDegreeTheory E] {f : E → E} {U : Set E}
    (hf : IsCondensingAdmissible f U) (hne : ∀ x ∈ U, f x ≠ x) :
    condensingDegree f U = 0 := by
  by_contra hdeg
  rcases exists_mem_and_fixedPoint_of_condensingDegree_ne_zero hf hdeg with ⟨x, hxU, hfx⟩
  exact hne x hxU hfx

/-- On the empty domain, `condensingDegree f ∅ = 0` for every map `f : E → E`. -/
@[simp, grind =]
theorem condensingDegree_empty [CondensingDegreeTheory E] (f : E → E) :
    condensingDegree f ∅ = 0 := by
  have hcond_empty : IsCondensingOn f (closure (∅ : Set E)) := by rw [isCondensingOn_iff]; simp
  have hadm : IsCondensingAdmissible f ∅ :=
    ⟨isOpen_empty, Bornology.isBounded_empty, by simp, hcond_empty, by simp⟩
  exact condensingDegree_eq_zero_of_forall_ne hadm (by simp)

/-- Domain additivity of `condensingDegree` over disjoint open subsets omitting all fixed points on
their complement in `closure U`. -/
theorem condensingDegree_add_of_disjoint [CondensingDegreeTheory E] {f : E → E}
    {U U₁ U₂ : Set E} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f (closure U)) (hf_cond : IsCondensingOn f (closure U))
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hdisj : Disjoint U₁ U₂)
    (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U) (hne : ∀ x ∈ closure U \ (U₁ ∪ U₂), f x ≠ x) :
    condensingDegree f U = condensingDegree f U₁ + condensingDegree f U₂ :=
  CondensingDegreeTheory.deg_add_of_disjoint hU_open hU_bdd hf_cont hf_cond hU₁ hU₂ hdisj
    hsub₁ hsub₂ hne

/-- Excision property of `condensingDegree`: if `V ⊆ U` are open with `U` bounded, `f` is
continuous and condensing on `closure U`, and `f` has no fixed points on `closure U \ V`, then
`condensingDegree f U = condensingDegree f V`. -/
theorem condensingDegree_excision [CondensingDegreeTheory E] {f : E → E} {U V : Set E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hV_open : IsOpen V) (hVU : V ⊆ U)
    (hf_cont : ContinuousOn f (closure U)) (hf_cond : IsCondensingOn f (closure U))
    (hne : ∀ x ∈ closure U \ V, f x ≠ x) : condensingDegree f U = condensingDegree f V := by
  have hadd := condensingDegree_add_of_disjoint hU_open hU_bdd hf_cont hf_cond
    hV_open isOpen_empty (Set.disjoint_empty V) hVU (Set.empty_subset U)
    (by simpa only [Set.union_empty] using hne)
  rwa [condensingDegree_empty, add_zero] at hadd

/-- Collective homotopy invariance of `condensingDegree`. -/
theorem IsCondensingHomotopy.condensingDegree_eq [CondensingDegreeTheory E] {H : ℝ → E → E}
    {U : Set E} (hH : IsCondensingHomotopy H U) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    condensingDegree (H t) U = condensingDegree (H 0) U :=
  CondensingDegreeTheory.deg_homotopy_invariant hH t ht

/-- Straight-line homotopy admissibility: if `f` and `g` are continuous and condensing on
`closure U` for bounded open `U`, and `linearHomotopy f g t x ≠ x` for all `t ∈ Set.Icc 0 1` and
`x ∈ frontier U`, then `linearHomotopy f g` is an admissible collective condensing homotopy on `U`.
-/
theorem isCondensingHomotopy_linearHomotopy {f g : E → E} {U : Set E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f (closure U)) (hg_cont : ContinuousOn g (closure U))
    (hf_cond : IsCondensingOn f (closure U)) (hg_cond : IsCondensingOn g (closure U))
    (hfront : ∀ t ∈ Set.Icc 0 1, ∀ x ∈ frontier U, linearHomotopy f g t x ≠ x) :
    IsCondensingHomotopy (linearHomotopy f g) U := by
  have hcont_H : ContinuousOn (Function.uncurry (linearHomotopy f g))
      (Set.Icc 0 1 ×ˢ closure U) := by
    rw [linearHomotopy_def]
    have ht : ContinuousOn (fun p : ℝ × E ↦ 1 - p.1) (Set.Icc 0 1 ×ˢ closure U) :=
      (continuous_const.sub continuous_fst).continuousOn
    have hs : ContinuousOn (fun p : ℝ × E ↦ p.1) (Set.Icc 0 1 ×ˢ closure U) :=
      continuous_fst.continuousOn
    have hf' : ContinuousOn (fun p : ℝ × E ↦ f p.2) (Set.Icc 0 1 ×ˢ closure U) :=
      hf_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    have hg' : ContinuousOn (fun p : ℝ × E ↦ g p.2) (Set.Icc 0 1 ×ˢ closure U) :=
      hg_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact (ht.smul hf').add (hs.smul hg')
  refine ⟨hU_open, hU_bdd, hcont_H, fun b hbs hb ↦ ?_, hfront⟩
  rw [isCondensingOn_iff] at hf_cond hg_cond
  rcases hf_cond b hbs hb with ⟨hfb_bdd, hfb_lt⟩
  rcases hg_cond b hbs hb with ⟨hgb_bdd, hgb_lt⟩
  rw [linearHomotopy_def]
  refine ⟨isBounded_straightLineHomotopy_image hfb_bdd hgb_bdd, fun hpos ↦ ?_⟩
  exact (kuratowskiMeasure_straightLineHomotopy_image_le hfb_bdd hgb_bdd).trans_lt
    (max_lt (hfb_lt hpos) (hgb_lt hpos))

/-- Straight-line homotopy invariance of `condensingDegree`. -/
theorem condensingDegree_eq_of_linearHomotopy_ne [CondensingDegreeTheory E] {f g : E → E}
    {U : Set E} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f (closure U)) (hg_cont : ContinuousOn g (closure U))
    (hf_cond : IsCondensingOn f (closure U)) (hg_cond : IsCondensingOn g (closure U))
    (hfront : ∀ t ∈ Set.Icc 0 1, ∀ x ∈ frontier U, linearHomotopy f g t x ≠ x) :
    condensingDegree g U = condensingDegree f U := by
  have hH := isCondensingHomotopy_linearHomotopy hU_open hU_bdd hf_cont hg_cont hf_cond hg_cond
    hfront
  have heq := hH.condensingDegree_eq (t := 1) ⟨zero_le_one, le_rfl⟩
  rwa [linearHomotopy_zero, linearHomotopy_one] at heq

/-- Boundary determination of `condensingDegree`: two admissible condensing maps that agree on
`frontier U` have equal condensing degree on `U`. -/
theorem condensingDegree_eq_of_eqOn_frontier [CondensingDegreeTheory E] {f g : E → E} {U : Set E}
    (hf : IsCondensingAdmissible f U) (hg : IsCondensingAdmissible g U)
    (heq : Set.EqOn f g (frontier U)) : condensingDegree g U = condensingDegree f U := by
  refine condensingDegree_eq_of_linearHomotopy_ne hf.1 hf.2.1 hf.2.2.1 hg.2.2.1
    hf.2.2.2.1 hg.2.2.2.1 fun t _ x hx ↦ ?_
  rw [linearHomotopy_apply, heq hx, sub_smul, one_smul, sub_add_cancel]; exact hg.2.2.2.2 x hx

/-- Leray–Schauder / Schaefer radial continuation principle for condensing maps: if `U` is a
bounded open neighborhood of `0`, `f : E → E` is continuous and condensing on `closure U`, and no
`x ∈ frontier U` and `t ∈ Set.Ioo (0 : ℝ) 1` satisfy `t • f x = x`, then `f` admits a fixed point
in `closure U`. -/
theorem exists_fixedPoint_of_leraySchauder_boundary [CondensingDegreeTheory E] {f : E → E}
    {U : Set E} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (h0 : (0 : E) ∈ U)
    (hf_cont : ContinuousOn f (closure U)) (hf_cond : IsCondensingOn f (closure U))
    (hbdy : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ frontier U, t • f x ≠ x) :
    ∃ x ∈ closure U, f x = x := by
  by_cases hfp_bdy : ∃ x ∈ frontier U, f x = x
  · rcases hfp_bdy with ⟨x, hx, hfx⟩; exact ⟨x, hx.1, hfx⟩
  · push Not at hfp_bdy
    have hfront : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier U,
        linearHomotopy (fun _ ↦ 0) f t x ≠ x := by
      intro t ht x hx; rw [linearHomotopy_apply, smul_zero, zero_add]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [zero_smul]; exact fun h0x ↦ hx.2 (by rwa [← h0x, hU_open.interior_eq])
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rw [one_smul]; exact hfp_bdy x hx
        · exact hbdy t ⟨ht0, ht1⟩ x hx
    have hdeg : condensingDegree f U = 1 := by
      rw [condensingDegree_eq_of_linearHomotopy_ne hU_open hU_bdd continuousOn_const hf_cont
        (isCondensingOn_const 0 _) hf_cond hfront, condensingDegree_zero_of_mem hU_open hU_bdd h0]
    have hadm : IsCondensingAdmissible f U := ⟨hU_open, hU_bdd, hf_cont, hf_cond, hfp_bdy⟩
    rcases exists_mem_and_fixedPoint_of_condensingDegree_ne_zero hadm (by omega) with
      ⟨x, hxU, hfx⟩
    exact ⟨x, subset_closure hxU, hfx⟩

/-- Sadovskii closed-ball fixed-point consequence: if `r > 0` and `f : E → E` is continuous and
condensing on `Metric.closedBall 0 r` with
`Set.MapsTo f (Metric.closedBall 0 r) (Metric.closedBall 0 r)`, then `f` admits a fixed point in
`Metric.closedBall 0 r`. -/
theorem exists_fixedPoint_closedBall_of_isCondensingOn [CondensingDegreeTheory E] {f : E → E}
    {r : ℝ} (hr : 0 < r) (hf_cont : ContinuousOn f (Metric.closedBall 0 r))
    (hf_cond : IsCondensingOn f (Metric.closedBall 0 r))
    (hmaps : Set.MapsTo f (Metric.closedBall 0 r) (Metric.closedBall 0 r)) :
    ∃ x ∈ Metric.closedBall (0 : E) r, f x = x := by
  have hcl : closure (Metric.ball (0 : E) r) ⊆ Metric.closedBall 0 r :=
    Metric.closure_ball_subset_closedBall
  have hex := exists_fixedPoint_of_leraySchauder_boundary (U := Metric.ball (0 : E) r)
    Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self hr)
    (hf_cont.mono hcl) (hf_cond.mono hcl) ?_
  · rcases hex with ⟨x, hx, hfx⟩; exact ⟨x, hcl hx, hfx⟩
  · intro t ht x hx heq
    have hx_norm : ‖x‖ = r := by
      simpa using (frontier_ball (0 : E) hr.ne' ▸ hx : x ∈ Metric.sphere (0 : E) r)
    have hfx_le : ‖f x‖ ≤ r := mem_closedBall_zero_iff.mp (hmaps (hcl hx.1))
    have hlt : ‖t • f x‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_mul_of_nonneg_left hfx_le ht.1.le).trans_lt
        ((mul_lt_mul_of_pos_right ht.2 hr).trans_eq (one_mul r))
    rw [heq, hx_norm] at hlt; exact lt_irrefl r hlt

end NussbaumSadovskiiDegree

section CondensingBrouwerBridgeAndWitnesses

open BoundedContinuousFunction

/-- Given any `BrouwerDegreeTheory E` on a real normed space `E`, assigning to `(f, U)` the Brouwer
degree at `0` of the perturbation field `x ↦ x - f x` satisfies all five axioms of a
Nussbaum–Sadovskii condensing degree (`IsCondensingDegree`). -/
theorem isCondensingDegree_brouwerDegreeZero_id_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [BrouwerDegreeTheory E] :
    IsCondensingDegree (fun (f : E → E) (U : Set E) ↦ brouwerDegreeZero (fun x ↦ x - f x) U) := by
  refine ⟨fun h ↦ brouwerDegreeZero_congr_closure fun x hx ↦ by simp [h hx],
    fun hf hdeg ↦ ?_, fun hUo hUb h0 ↦ ?_,
    fun hUo hUb hfc _ hU1 hU2 hdisj hsub1 hsub2 hne ↦ ?_,
    fun {H U} hH t ht ↦ ?_⟩
  · have h := hf.isAdmissiblePair_id_sub
    rcases exists_mem_and_eq_zero_of_brouwerDegreeZero_ne_zero h.isOpen h.isBounded
      h.continuousOn h.notMem_image_frontier hdeg with ⟨x, hxU, hsub⟩
    exact ⟨x, hxU, (sub_eq_zero.mp hsub).symm⟩
  · dsimp only
    have hid : (fun x : E ↦ x - (0 : E)) = id := by ext x; simp
    rw [hid]
    exact brouwerDegreeZero_id hUo hUb h0
  · refine brouwerDegreeZero_add_of_disjoint hUo hUb (continuousOn_id.sub hfc) hU1 hU2 hdisj
      hsub1 hsub2 ?_
    rintro ⟨x, hx, hsub⟩
    exact hne x hx (sub_eq_zero.mp hsub).symm
  · dsimp only
    rw [brouwerDegreeZero_def, brouwerDegreeZero_def]
    exact brouwerDegree_homotopy_invariant (H := fun s x ↦ x - H s x) (y := fun _ ↦ 0)
      hH.1 hH.2.1 (continuous_snd.continuousOn.sub hH.2.2.1) continuousOn_const
      (fun s hs ⟨x, hx, hsub⟩ ↦ hH.2.2.2.2 s hs x hx (sub_eq_zero.mp hsub).symm) ht

/-- Canonical low-priority `CondensingDegreeTheory E` instance induced by `BrouwerDegreeTheory E`
via `deg f U := brouwerDegreeZero (fun x ↦ x - f x) U`. -/
noncomputable instance (priority := low) instCondensingDegreeTheoryOfBrouwer {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [BrouwerDegreeTheory E] : CondensingDegreeTheory E :=
  CondensingDegreeTheory.ofIsCondensingDegree isCondensingDegree_brouwerDegreeZero_id_sub

/-- On a real normed space `E` carrying `BrouwerDegreeTheory E`, the Nussbaum–Sadovskii degree
`condensingDegree f U` coincides with `brouwerDegreeZero (fun x ↦ x - f x) U`. -/
theorem condensingDegree_eq_brouwerDegreeZero_id_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [BrouwerDegreeTheory E] (f : E → E) (U : Set E) :
    condensingDegree f U = brouwerDegreeZero (fun x ↦ x - f x) U := rfl

/-- Concrete evaluation on `ℝ`: the halving contraction `x ↦ x / 2` on `Set.Ioo (-1) 1` has
Nussbaum–Sadovskii condensing degree `1`. -/
theorem condensingDegree_real_halving_Ioo :
    condensingDegree (fun x : ℝ ↦ x / 2) (Set.Ioo (-1) 1) = 1 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x / 2) (closure (Set.Ioo (-1) 1)) :=
    (continuous_id'.div_const 2).continuousOn
  have h0_cond : IsCondensingOn (fun _ : ℝ ↦ (0 : ℝ)) (closure (Set.Ioo (-1) 1)) :=
    isCondensingOn_of_continuousOn_properSpace isClosed_closure continuousOn_const
  have hf_cond : IsCondensingOn (fun x : ℝ ↦ x / 2) (closure (Set.Ioo (-1) 1)) :=
    isCondensingOn_of_continuousOn_properSpace isClosed_closure hcont
  rw [condensingDegree_eq_of_linearHomotopy_ne isOpen_Ioo (Metric.isBounded_Ioo (-1) 1)
    continuousOn_const hcont h0_cond hf_cond]
  · exact condensingDegree_zero_of_mem isOpen_Ioo (Metric.isBounded_Ioo (-1) 1) (by norm_num)
  · intro t ht x hx heq
    have hx_bdy : x = -1 ∨ x = 1 := by
      rwa [frontier_Ioo (by norm_num : (-1 : ℝ) < 1), Set.mem_insert_iff, Set.mem_singleton_iff]
        at hx
    simp only [linearHomotopy_apply, smul_eq_mul, mul_zero, zero_add] at heq
    rcases hx_bdy with rfl | rfl <;> linarith [ht.1, ht.2]

private lemma one_le_norm_of_mem_frontier_unitBall {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (hx : x ∈ frontier (Metric.ball (0 : E) 1)) : 1 ≤ ‖x‖ := by
  have hx_not : x ∉ Metric.ball (0 : E) 1 :=
    (Metric.isOpen_ball (x := (0 : E)) (ε := 1)).interior_eq ▸ hx.2
  exact not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx_not)

private lemma one_mem_frontier_Ioo_neg_one_one : (1 : ℝ) ∈ frontier (Set.Ioo (-1) 1) := by
  rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]; exact Set.mem_insert_of_mem _ rfl

/-- There exists a nonempty admissible condensing pair on `ℕ →ᵇ ℝ`. -/
theorem exists_isCondensingAdmissible :
    ∃ (f : (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) (U : Set (ℕ →ᵇ ℝ)), U.Nonempty ∧ IsCondensingAdmissible f U := by
  refine ⟨fun x ↦ (1 / 2 : ℝ) • x, Metric.ball 0 1, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    Metric.isOpen_ball, Metric.isBounded_ball, (continuous_const_smul _).continuousOn,
    isCondensingOn_half_smul_bcf _, fun x hx heq ↦ ?_⟩
  have hge := one_le_norm_of_mem_frontier_unitBall hx
  have hnorm : ‖(1 / 2 : ℝ) • x‖ = (1 / 2) * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  dsimp only at heq; rw [heq] at hnorm; linarith

/-- Not every pair `(f, U)` on `ℝ` is an admissible condensing pair. -/
theorem exists_not_isCondensingAdmissible :
    ∃ (f : ℝ → ℝ) (U : Set ℝ), ¬ IsCondensingAdmissible f U :=
  ⟨id, Set.Ioo (-1) 1, fun h ↦ h.2.2.2.2 1 one_mem_frontier_Ioo_neg_one_one rfl⟩

/-- There exists an admissible collective condensing homotopy on a nonempty open subset of
`ℕ →ᵇ ℝ`. -/
theorem exists_isCondensingHomotopy :
    ∃ (H : ℝ → (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) (U : Set (ℕ →ᵇ ℝ)), U.Nonempty ∧ IsCondensingHomotopy H U := by
  refine ⟨linearHomotopy (fun _ ↦ 0) (fun x ↦ (1 / 2 : ℝ) • x), Metric.ball 0 1,
    ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    isCondensingHomotopy_linearHomotopy Metric.isOpen_ball Metric.isBounded_ball
      continuousOn_const (continuous_const_smul _).continuousOn (isCondensingOn_const 0 _)
      (isCondensingOn_half_smul_bcf _) fun t ht x hx heq ↦ ?_⟩
  have hge := one_le_norm_of_mem_frontier_unitBall hx
  have hnorm : ‖linearHomotopy (fun _ : ℕ →ᵇ ℝ ↦ (0 : ℕ →ᵇ ℝ))
      (fun y ↦ (1 / 2 : ℝ) • y) t x‖ ≤ (1 / 2) * ‖x‖ := by
    rw [linearHomotopy_apply, smul_zero, zero_add, smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ht.1 (by norm_num))]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (norm_nonneg x)
  rw [heq] at hnorm; linarith

/-- Not every homotopy on `ℝ` is an admissible collective condensing homotopy. -/
theorem exists_not_isCondensingHomotopy :
    ∃ (H : ℝ → ℝ → ℝ) (U : Set ℝ), ¬ IsCondensingHomotopy H U :=
  ⟨fun _ x ↦ x, Set.Ioo (-1) 1,
    fun h ↦ h.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩ 1 one_mem_frontier_Ioo_neg_one_one rfl⟩

/-- There exists a condensing topological degree functional on `ℝ`. -/
theorem exists_isCondensingDegree : ∃ d : (ℝ → ℝ) → Set ℝ → ℤ, IsCondensingDegree d :=
  ⟨CondensingDegreeTheory.deg, CondensingDegreeTheory.isCondensingDegree_deg⟩

/-- Not every integer-valued functional on `(ℝ → ℝ) × Set ℝ` is a condensing degree. -/
theorem exists_not_isCondensingDegree : ∃ d : (ℝ → ℝ) → Set ℝ → ℤ, ¬ IsCondensingDegree d :=
  ⟨fun _ _ ↦ 0, fun hd ↦ by
    have h1 := hd.2.2.1 isOpen_Ioo (Metric.isBounded_Ioo (-1) 1) (by norm_num); norm_num at h1⟩

end CondensingBrouwerBridgeAndWitnesses

end Dynamics
