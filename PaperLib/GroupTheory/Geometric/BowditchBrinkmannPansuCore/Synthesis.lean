module

public import PaperLib.GroupTheory.Geometric.BowditchBrinkmannPansuCore.FlaringAutomorphism
public import PaperLib.GroupTheory.Geometric.BowditchBrinkmannPansuCore.PaulinRescaling

import PaperLib.GroupTheory.Geometric.BowditchBrinkmannPansuCore.SmallCancellationHNN
import PaperLib.GroupTheory.Geometric.BowditchBrinkmannPansuCore.SphericalGrowthCore
import PaperLib.GroupTheory.GraphOfGroups.TorsionFree

/-!
# Synthesis of Core Foundations: Paulin Rescaling, Flaring, HNN Embeddings, and Spherical Growth

Synthesizes the paper-independent, standard-Lean-axioms foundations developed across the four
sibling modules of `BowditchBrinkmannPansuCore` inside `namespace PaperLib`:

1. **Paulin $\mathbb{R}$-tree dichotomy for word-hyperbolic groups**:
   every word-hyperbolic group $G$ either has finite outer automorphism group $\mathrm{Out}(G)$ or
   admits an isometric action without global fixed points on a nonempty complete real tree
   (`PaperLib.Group.wordHyperbolic_outAut_realTree_dichotomy`,
   `PaperLib.Group.finite_outAut_of_no_realTree_action`).
2. **Cyclic flaring, atoroidality, and free-by-cyclic corridor control**:
   threshold-zero cyclic flaring implies atoroidality, outer-automorphism cyclic flaring, and
   bilateral word-length distortion estimates in the mapping torus `FreeByCyclic G Φ`
   (`PaperLib.MulAut.OutAut.hasCyclicFlaring_atoroidal_summary`).
3. **Torsion-free mapping tori and universal HNN / two-generator embeddings**:
   `FreeByCyclic F Φ` preserves `IsMulTorsionFree` and `Countable`, and every countable
   torsion-free group (in particular `FreeByCyclic (FreeGroup (Fin d)) Φ`) simultaneously embeds
   into a two-generated torsion-free group and into a countable torsion-free group with two
   conjugacy classes (`PaperLib.FreeByCyclic.isMulTorsionFree`,
   `PaperLib.FreeByCyclic.exists_twoConjugacyClasses_torsionFree_embedding`,
   `PaperLib.Group.exists_torsionFree_twoGen_and_twoConj_embeddings`).
4. **Joint cross-pillar non-vacuity verification**:
   an unnamed `example` combines Paulin rescaling on $F_2$, Anosov flaring on $\mathbb{Z}^2$,
   torsion-free HNN and $C'(1/6)$ relator factor embeddings, quadratic spherical word growth over
   `PaperLib.Group.nonStdInt3ZMod6GenFinset`, and cubic Heisenberg Carnot shell bounds.

## Main results

* `PaperLib.Group.wordHyperbolic_outAut_realTree_dichotomy`,
  `PaperLib.Group.finite_outAut_of_no_realTree_action`
* `PaperLib.MulAut.OutAut.hasCyclicFlaring_atoroidal_summary`
* `PaperLib.FreeByCyclic.isMulTorsionFree`, `PaperLib.FreeByCyclic.countable`,
  `PaperLib.FreeByCyclic.exists_twoConjugacyClasses_torsionFree_embedding`,
  `PaperLib.Group.exists_torsionFree_twoGen_and_twoConj_embeddings`

## References

* M. Bestvina, *Degenerations of the hyperbolic space*, *Duke Math. J.* **56** (1988), no. 1,
  143--161.
* F. Paulin, *Outer automorphisms of hyperbolic groups and small actions on $\mathbb{R}$-trees*,
  in *Arboreal Group Theory*, MSRI Publ. **19**, Springer, New York (1991), 331--343.
* M. Bestvina and M. Feighn, *A combination theorem for negatively curved groups*, *J. Differential
  Geom.* **35** (1992), no. 1, 85--101.
* P. Brinkmann, *Hyperbolic automorphisms of free groups*, *Geom. Funct. Anal.* **10** (2000),
  no. 5, 1071--1089.
* G. Higman, B. H. Neumann, and H. Neumann, *Embedding theorems for groups*, *J. London Math.
  Soc.* **24** (1949), 247--254.
* D. Osin, *Small cancellations over relatively hyperbolic groups and embedding theorems*, *Ann. of
  Math.* (2) **172** (2010), no. 1, 1--39.
* T. Coulhon and L. Saloff-Coste, *Isopérimétrie pour les groupes et les variétés*, *Rev. Mat.
  Iberoam.* **9** (1993), no. 2, 293--314.
* E. Breuillard and E. Le Donne, *On the rate of convergence to the asymptotic cone for nilpotent
  groups and subFinsler geometry*, *Proc. Natl. Acad. Sci. USA* **110** (2013), no. 48,
  19220--19226.

## Tags

geometric group theory, Paulin rescaling, flaring, HNN embedding, spherical growth, Carnot group
-/

public section

universe u

namespace PaperLib

namespace Group

section PaulinDichotomy

/-- **Paulin Real-Tree Dichotomy**: every word-hyperbolic group `G : Type u` either has finite outer
automorphism group `MulAut.OutAut G` or admits an isometric action `ρ : G →* (T ≃ᵢ T)` on a
nonempty complete `Metric.IsRealTree T` (in universe `u`) with no global fixed point. -/
theorem wordHyperbolic_outAut_realTree_dichotomy {G : Type u} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G) :
    Finite (_root_.MulAut.OutAut G) ∨
      ∃ (T : Type u) (_ : MetricSpace T) (_ : CompleteSpace T) (_ : Nonempty T)
        (_ : _root_.Metric.IsRealTree T) (ρ : G →* (T ≃ᵢ T)), ∀ p : T, ∃ g : G, ρ g p ≠ p := by
  rcases finite_or_infinite (_root_.MulAut.OutAut G) with hfin | hinf
  · exact Or.inl hfin
  · exact Or.inr (exists_isRealTree_no_globalFixedPoint_of_infinite_outAut hG hinf)

/-- **Bestvina–Paulin Finiteness Criterion**: if every isometric action of a word-hyperbolic
group `G : Type u` on a nonempty complete `Metric.IsRealTree T` in universe `u` has a global fixed
point, then `MulAut.OutAut G` is finite. -/
theorem finite_outAut_of_no_realTree_action {G : Type u} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G)
    (hFix : ∀ (T : Type u) [MetricSpace T] [CompleteSpace T] [Nonempty T]
      [_root_.Metric.IsRealTree T] (ρ : G →* (T ≃ᵢ T)), ∃ p : T, ∀ g : G, ρ g p = p) :
    Finite (_root_.MulAut.OutAut G) := by
  refine (wordHyperbolic_outAut_realTree_dichotomy hG).resolve_right ?_
  rintro ⟨T, _, _, _, _, ρ, hnofix⟩
  obtain ⟨p, hp⟩ := hFix T ρ
  obtain ⟨g, hg⟩ := hnofix p
  exact hg (hp g)

end PaulinDichotomy

end Group

namespace MulAut.OutAut

/-- **Flaring–Atoroidality–Corridor Synthesis**: if `S` generates `G` and `Φ : MulAut G` satisfies
threshold-zero cyclic flaring `HasCyclicFlaringWith S k lam 0 Φ`, then `Φ` is atoroidal, its
outer class `MulAut.outAutMk G Φ` satisfies `PaperLib.MulAut.OutAut.HasCyclicFlaring S` and
`PaperLib.MulAut.OutAut.IsAtoroidal`, and conjugation by `t ^ m` in `FreeByCyclic G Φ` satisfies
the corridor bound
`wordLength (genSetOf S Φ) (inl ((Φ ^ m) w)) ≤ wordLength (genSetOf S Φ) (inl w) + 2 * m.natAbs`.
-/
theorem hasCyclicFlaring_atoroidal_summary {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {k : ℕ} {lam : ℝ} {Φ : _root_.MulAut G}
    (h : PaperLib.MulAut.HasCyclicFlaringWith S k lam 0 Φ) :
    PaperLib.MulAut.IsAtoroidal Φ ∧
      HasCyclicFlaring S (_root_.MulAut.outAutMk G Φ) ∧
      IsAtoroidal (_root_.MulAut.outAutMk G Φ) ∧
      ∀ (m : ℤ) (w : G),
        _root_.Group.wordLength (FreeByCyclic.genSetOf S Φ) (SemidirectProduct.inl ((Φ ^ m) w)) ≤
          _root_.Group.wordLength (FreeByCyclic.genSetOf S Φ) (SemidirectProduct.inl w) +
            2 * m.natAbs := by
  have hAt : PaperLib.MulAut.IsAtoroidal Φ := h.isAtoroidal_of_zero hS
  have hFl : PaperLib.MulAut.HasCyclicFlaring S Φ :=
    (PaperLib.MulAut.hasCyclicFlaring_iff S Φ).mpr ⟨k, lam, 0, h⟩
  refine ⟨hAt, (hasCyclicFlaring_outAutMk S Φ).mpr hFl,
    (isAtoroidal_outAutMk Φ).mpr hAt,
    fun m w ↦ FreeByCyclic.wordLength_inl_zpow_map_le hS Φ m w⟩

end MulAut.OutAut

namespace FreeByCyclic

private theorem isMulTorsionFree_multiplicative_int : IsMulTorsionFree (Multiplicative ℤ) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin ↦ by
    obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hmul : (n : ℤ) * Multiplicative.toAdd x = 0 := by
      have h := congrArg Multiplicative.toAdd hxn
      simpa only [toAdd_pow, nsmul_eq_mul, toAdd_one] using h
    have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
    exact hx (Multiplicative.toAdd.injective (by
      simpa only [toAdd_one] using (mul_eq_zero.mp hmul).resolve_left hnz))

/-- **Torsion-freeness of `FreeByCyclic`**: whenever `F` is torsion-free (`IsMulTorsionFree F`)
and `Φ : MulAut F`, the mapping torus `FreeByCyclic F Φ` is torsion-free. -/
theorem isMulTorsionFree {F : Type*} [Group F] [IsMulTorsionFree F] (Φ : _root_.MulAut F) :
    IsMulTorsionFree (_root_.FreeByCyclic F Φ) := by
  let _ : IsMulTorsionFree (Multiplicative ℤ) := isMulTorsionFree_multiplicative_int
  exact SemidirectProduct.isMulTorsionFree

/-- **Countability of `FreeByCyclic`**: whenever `F` is countable, `FreeByCyclic F Φ` is
countable. -/
theorem countable {F : Type*} [Group F] [Countable F] (Φ : _root_.MulAut F) :
    Countable (_root_.FreeByCyclic F Φ) := by
  have hcnt_Z : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  have hinj : Function.Injective (fun x : _root_.FreeByCyclic F Φ ↦ (x.left, x.right)) :=
    fun _ _ h ↦ SemidirectProduct.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  exact hinj.countable

/-- Any countable torsion-free free-by-cyclic group `FreeByCyclic F Φ` (with `F : Type u`)
simultaneously embeds into a two-generated torsion-free group and into a countable torsion-free
group with exactly two conjugacy classes. -/
theorem exists_twoConjugacyClasses_torsionFree_embedding (F : Type u) [Group F] [Countable F]
    [IsMulTorsionFree F] (Φ : _root_.MulAut F) :
    (∃ (G₂ : Type u) (_ : Group G₂) (g₀ g₁ : G₂) (e₂ : _root_.FreeByCyclic F Φ →* G₂),
      Subgroup.closure ({g₀, g₁} : Set G₂) = ⊤ ∧ IsMulTorsionFree G₂ ∧
        Function.Injective e₂) ∧
    (∃ (Gcc : Type u) (_ : Group Gcc) (φ : _root_.FreeByCyclic F Φ →* Gcc),
      Function.Injective φ ∧ Countable Gcc ∧ Nontrivial Gcc ∧ IsMulTorsionFree Gcc ∧
        Nat.card (ConjClasses Gcc) = 2 ∧ ∀ a b : Gcc, a ≠ 1 → b ≠ 1 → IsConj a b) := by
  have _ : Countable (_root_.FreeByCyclic F Φ) := countable Φ
  have _ : IsMulTorsionFree (_root_.FreeByCyclic F Φ) := isMulTorsionFree Φ
  exact ⟨Group.exists_twoGen_torsionFree_embedding (_root_.FreeByCyclic F Φ),
    Group.exists_countable_torsionFree_twoConjugacyClasses_embedding (_root_.FreeByCyclic F Φ)⟩

end FreeByCyclic

namespace Group

/-- Every countable torsion-free group `H : Type u` embeds both into a two-generated torsion-free
group `G₂ : Type u` and into a countable, nontrivial, torsion-free group `Gcc : Type u` with
exactly two conjugacy classes. -/
theorem exists_torsionFree_twoGen_and_twoConj_embeddings (H : Type u) [Group H] [Countable H]
    [IsMulTorsionFree H] :
    (∃ (G₂ : Type u) (_ : Group G₂) (h₀ h₁ : G₂) (e : H →* G₂),
      Subgroup.closure ({h₀, h₁} : Set G₂) = ⊤ ∧ IsMulTorsionFree G₂ ∧ Function.Injective e) ∧
    (∃ (Gcc : Type u) (_ : Group Gcc) (φ : H →* Gcc),
      Function.Injective φ ∧ Countable Gcc ∧ Nontrivial Gcc ∧ IsMulTorsionFree Gcc ∧
        Nat.card (ConjClasses Gcc) = 2 ∧ ∀ a b : Gcc, a ≠ 1 → b ≠ 1 → IsConj a b) :=
  ⟨exists_twoGen_torsionFree_embedding H,
    exists_countable_torsionFree_twoConjugacyClasses_embedding H⟩

-- Joint non-degenerate cross-pillar verification across all four modules
example :
    (TauCeti.IsWordHyperbolicGroup (_root_.FreeGroup (Fin 2)) ∧
      Infinite (_root_.MulAut.OutAut (_root_.FreeGroup (Fin 2))) ∧
      ∃ (T : Type) (_ : MetricSpace T) (_ : CompleteSpace T) (_ : Nonempty T)
        (_ : _root_.Metric.IsRealTree T) (ρ : _root_.FreeGroup (Fin 2) →* (T ≃ᵢ T)),
        ∀ p : T, ∃ g : _root_.FreeGroup (Fin 2), ρ g p ≠ p) ∧
    (MulAut.HasCyclicFlaringWith intProdBasisGenSet 4 2 0 MulAut.fibAut ∧
      MulAut.IsAtoroidal MulAut.fibAut ∧
      ¬ MulAut.HasCyclicFlaring (Set.range (_root_.FreeGroup.of : Fin 2 → _root_.FreeGroup (Fin 2)))
        _root_.FreeGroup.nielsenFinTwoEquiv ∧
      ¬ MulAut.IsAtoroidal _root_.FreeGroup.nielsenFinTwoEquiv) ∧
    (IsMulTorsionFree (_root_.FreeByCyclic (_root_.FreeGroup (Fin 2))
        _root_.FreeGroup.nielsenFinTwoEquiv) ∧
      Countable (_root_.FreeByCyclic (_root_.FreeGroup (Fin 2))
        _root_.FreeGroup.nielsenFinTwoEquiv) ∧
      (∃ (Gcc : Type) (_ : Group Gcc)
          (φ : _root_.FreeByCyclic (_root_.FreeGroup (Fin 2))
            _root_.FreeGroup.nielsenFinTwoEquiv →* Gcc),
        Function.Injective φ ∧ Countable Gcc ∧ Nontrivial Gcc ∧ IsMulTorsionFree Gcc ∧
          Nat.card (ConjClasses Gcc) = 2) ∧
      (smallCancBoolIntRelators.Nonempty ∧
        Monoid.CoprodI.SatisfiesSmallCanc 6 smallCancBoolIntRelators ∧
        (∀ i : Bool, Function.Injective
          ((QuotientGroup.mk' (Subgroup.normalClosure smallCancBoolIntRelators)).comp
            (Monoid.CoprodI.of (i := i)))) ∧
        ∀ {i j : Bool}, i ≠ j →
          Disjoint
            ((QuotientGroup.mk' (Subgroup.normalClosure smallCancBoolIntRelators)).comp
              (Monoid.CoprodI.of (i := i))).range
            ((QuotientGroup.mk' (Subgroup.normalClosure smallCancBoolIntRelators)).comp
              (Monoid.CoprodI.of (i := j))).range)) ∧
    ((∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
        C₁ * (n : ℝ) ^ (2 : ℝ) ≤
            (_root_.Group.sphericalGrowth nonStdInt3ZMod6GenFinset n : ℝ) ∧
          (_root_.Group.sphericalGrowth nonStdInt3ZMod6GenFinset n : ℝ) ≤
            C₂ * (n : ℝ) ^ (2 : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (x : HeisenbergGroupN 1) {r : ℝ}, 1 ≤ r →
        HomogeneousGroup.haarMeasure (HeisenbergGroupN 1)
            (_root_.Metric.closedBall x (r + 1) \ _root_.Metric.closedBall x r) ≤
          ENNReal.ofReal (C * r ^ (3 : ℝ)) *
            HomogeneousGroup.haarMeasure (HeisenbergGroupN 1)
              (_root_.Metric.closedBall (1 : HeisenbergGroupN 1) 1))) := by
  have _ : Countable (_root_.FreeGroup (Fin 2)) :=
    (Function.Injective.countable (f := _root_.FreeGroup.toWord (α := Fin 2))
      fun x y h ↦ by
        rw [← _root_.FreeGroup.mk_toWord (x := x), ← _root_.FreeGroup.mk_toWord (x := y), h])
  have hFBC_tf : IsMulTorsionFree (_root_.FreeByCyclic (_root_.FreeGroup (Fin 2))
      _root_.FreeGroup.nielsenFinTwoEquiv) :=
    FreeByCyclic.isMulTorsionFree _root_.FreeGroup.nielsenFinTwoEquiv
  have hFBC_cnt : Countable (_root_.FreeByCyclic (_root_.FreeGroup (Fin 2))
      _root_.FreeGroup.nielsenFinTwoEquiv) :=
    FreeByCyclic.countable _root_.FreeGroup.nielsenFinTwoEquiv
  obtain ⟨Gcc, instGcc, φ, hφ, hcnt, hnt, htf, hcard, _⟩ :=
    exists_countable_torsionFree_twoConjugacyClasses_embedding
      (_root_.FreeByCyclic (_root_.FreeGroup (Fin 2)) _root_.FreeGroup.nielsenFinTwoEquiv)
  obtain ⟨hRne, hRsc⟩ := smallCancBoolIntRelators_satisfiesSmallCanc
  have hRinj : ∀ i : Bool, Function.Injective
      ((QuotientGroup.mk' (Subgroup.normalClosure smallCancBoolIntRelators)).comp
        (Monoid.CoprodI.of (i := i))) := fun i ↦
    Monoid.CoprodI.injective_quotient_comp_of hRsc i
  have hRdisj : ∀ {i j : Bool}, i ≠ j →
      Disjoint
        ((QuotientGroup.mk' (Subgroup.normalClosure smallCancBoolIntRelators)).comp
          (Monoid.CoprodI.of (i := i))).range
        ((QuotientGroup.mk' (Subgroup.normalClosure smallCancBoolIntRelators)).comp
          (Monoid.CoprodI.of (i := j))).range := fun hij ↦ by
    rw [disjoint_iff, MonoidHom.range_comp, MonoidHom.range_comp]
    exact Monoid.CoprodI.disjoint_map_quotient_range_of hRsc hij
  refine ⟨⟨isWordHyperbolicGroup_freeGroup_fin_two, infinite_outAut_freeGroup_fin_two,
      exists_isRealTree_no_globalFixedPoint_freeGroup_fin_two⟩,
    ⟨MulAut.hasCyclicFlaringWith_fibAut, MulAut.isAtoroidal_fibAut,
      FreeGroup.not_hasCyclicFlaring_nielsenFinTwoEquiv,
      FreeGroup.not_isAtoroidal_nielsenFinTwoEquiv⟩,
    ⟨hFBC_tf, hFBC_cnt, ⟨Gcc, instGcc, φ, hφ, hcnt, hnt, htf, hcard⟩,
      ⟨hRne, hRsc, hRinj, hRdisj⟩⟩,
    ⟨sphericalGrowth_bounds_nonStdInt3ZMod6,
      CarnotGroup.haarMeasure_annulus_heisenbergGroupNOne_le zero_lt_one⟩⟩

end Group

end PaperLib
