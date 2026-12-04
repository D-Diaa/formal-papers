module

public import TauCeti.Geometry.Symplectic.Lagrangian.Immersion

import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Self-Intersections of Lagrangian Immersions and Signed Intersection Parity

This module develops general, domain-agnostic foundations for the self-intersection geometry and
graded double-point parity of Lagrangian immersions:

1. **Ordered self-intersection locus and simple double points**: for any map $f \colon L \to Y$,
   the ordered self-intersection locus
   $\mathrm{SInt}(f) = \{p \in L \mid \exists q \in L,\; q \neq p \wedge f(p) = f(q)\}$ vanishes
   if and only if $f$ is injective, is invariant under post-composition with injective maps, and
   pulls back under source bijections. When $f$ has simple double points
   (`HasSimpleDoublePoints`), $\mathrm{SInt}(f)$ carries a canonical fixed-point-free involution
   (`doublePointPartner`) exchanging the two preimages of each geometric double point; when
   $\mathrm{SInt}(f)$ is finite, $|\mathrm{SInt}(f)| = 2\,|f(\mathrm{SInt}(f))|$ is even, so
   $|\mathrm{SInt}(f)| / 2 = |f(\mathrm{SInt}(f))|$ holds without truncation.
2. **Transverse self-intersections of Lagrangian immersions**: a map $f \colon L \to Y$ between
   charted spaces has transverse self-intersections (`HasTransverseSelfIntersections`) when
   $\mathrm{im}(df_p) + \mathrm{im}(df_q) = T_{f(p)} Y$ for all $p \neq q$ with $f(p) = f(q)$.
   This property is invariant under source and target diffeomorphisms and forces the two tangent
   images at every self-intersection of a Lagrangian immersion to be complementary Lagrangian
   subspaces.
3. **Signed self-intersection formula and parity decomposition in dimension $4k$**: the
   topological defect $2J(f) = f_*[L]\cdot f_*[L] - (-1)^k \chi(L)$ (`twoSignedSelfIntersection`)
   and graded sign $(-1)^{k + \mathrm{deg}}$ (`gradedSelfIntersectionSign`) satisfy the Seidel
   pairing invariance under $d_1 + d_2 = 2k$, exact even/odd count identities from the total count
   and signed sum, the forced even double-point theorem when $(-1)^k J \le 0$ and
   $|D| = |J| + 2m$ (in particular $m = 1$ yields one even and $|J| + 1$ odd geometric double
   points, hence two even ordered generators), and 2-to-1 ordered/geometric correspondence.
4. **Modulo-$2N$ grading parity obstruction for Lagrangian surgery**: the $\mathbb{Z}/(2N)$-grading
   compatibility condition $\mathrm{deg} \equiv 1 \pmod{2N}$ (`IsSurgeryGradableMod`) implies odd
   degree for every $N \in \mathbb{N}$, so any even-degree self-intersection (in particular degree
   $2$) obstructs $\mathbb{Z}/(2N)$-gradability.
5. **Standard planar witnesses**: explicit Lagrangian immersions in $(\mathbb{R}^2, dq \wedge dp)$
   witness a single transverse simple double point (`transverseAxesImmersion`), an embedded axis
   (`horizontalAxisImmersion`), a non-transverse double axis, and a triple self-intersection.

## Main declarations

- `TauCeti.selfIntersectionSet`, `TauCeti.selfIntersectionSet_eq_empty_iff_injective`,
  `TauCeti.selfIntersectionSet_comp_left_of_injective`, `TauCeti.selfIntersectionSet_comp_equiv`,
  `TauCeti.image_equiv_selfIntersectionSet_comp`, `TauCeti.image_selfIntersectionSet_comp_equiv`.
- `TauCeti.HasSimpleDoublePoints`, `TauCeti.HasSimpleDoublePoints.existsUnique_partner`,
  `TauCeti.HasSimpleDoublePoints.doublePointPartner`,
  `TauCeti.HasSimpleDoublePoints.card_selfIntersectionSet_eq_two_mul`,
  `TauCeti.HasSimpleDoublePoints.even_card_selfIntersectionSet`,
  `TauCeti.HasSimpleDoublePoints.two_dvd_card_selfIntersectionSet`,
  `TauCeti.HasSimpleDoublePoints.card_selfIntersectionSet_div_two`.
- `TauCeti.HasTransverseSelfIntersections`,
  `TauCeti.hasTransverseSelfIntersections_comp_diffeomorph_iff`,
  `TauCeti.hasTransverseSelfIntersections_diffeomorph_comp_iff`,
  `TauCeti.SymplecticForm.IsLagrangian.isCompl_of_sup_eq_top`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianImmersion.isCompl_range_mfderiv_of_transverse`,
  `TauCeti.mdifferentiableAt_sumElim_inl_iff`, `TauCeti.mdifferentiableAt_sumElim_inr_iff`,
  `TauCeti.mfderiv_sumElim_inl`, `TauCeti.mfderiv_sumElim_inr`.
- `TauCeti.twoSignedSelfIntersection`, `TauCeti.gradedSelfIntersectionSign`,
  `TauCeti.evenDoublePoints`, `TauCeti.oddDoublePoints`, `TauCeti.signedDoublePointSum`,
  `TauCeti.signedDoublePointSum_eq`, `TauCeti.two_mul_card_evenDoublePoints`,
  `TauCeti.two_mul_card_oddDoublePoints`, `TauCeti.abs_signedDoublePointSum_le_card`,
  `TauCeti.even_card_sub_abs_signedDoublePointSum`,
  `TauCeti.card_evenDoublePoints_eq_zero_iff`, `TauCeti.card_oddDoublePoints_eq_zero_iff`,
  `TauCeti.card_even_odd_of_nonpos_of_card_eq_add_two_mul`,
  `TauCeti.card_even_odd_of_nonpos_of_card_eq_add_two`,
  `TauCeti.even_card_of_involutive_ne`,
  `TauCeti.even_card_evenDoublePoints_of_seidelPairing`,
  `TauCeti.even_signedDoublePointSum_of_seidelPairing`,
  `TauCeti.card_evenDoublePoints_eq_two_mul_of_twoToOne`,
  `TauCeti.signedDoublePointSum_eq_two_mul_of_twoToOne`.
- `TauCeti.IsSurgeryGradableMod`, `TauCeti.isSurgeryGradableMod_iff`,
  `TauCeti.odd_of_isSurgeryGradableMod`, `TauCeti.not_isSurgeryGradableMod_of_even`,
  `TauCeti.isSurgeryGradableMod_one_iff`, `TauCeti.not_isSurgeryGradableMod_two`.
- `TauCeti.transverseAxesImmersion`, `TauCeti.isLagrangianImmersion_transverseAxesImmersion`,
  `TauCeti.selfIntersectionSet_transverseAxesImmersion`,
  `TauCeti.hasSimpleDoublePoints_transverseAxesImmersion`,
  `TauCeti.hasTransverseSelfIntersections_transverseAxesImmersion`,
  `TauCeti.horizontalAxisImmersion`, `TauCeti.isLagrangianImmersion_horizontalAxisImmersion`,
  `TauCeti.not_hasTransverseSelfIntersections_doubleHorizontalAxis`,
  `TauCeti.not_hasSimpleDoublePoints_tripleAxes`.
-/

@[expose] public section

open Function Module Set
open scoped ContDiff Manifold

namespace TauCeti

/-! ### 1. Ordered self-intersection locus and simple double points -/

section SelfIntersectionSet

variable {L L' Y Z : Type*}

/-- The ordered self-intersection locus of a map $f \colon L \to Y$, consisting of all points
$p \in L$ sharing their image with at least one distinct point $q \in L$. -/
def selfIntersectionSet (f : L → Y) : Set L :=
  {p : L | ∃ q : L, q ≠ p ∧ f p = f q}

theorem selfIntersectionSet_def (f : L → Y) :
    selfIntersectionSet f = {p : L | ∃ q : L, q ≠ p ∧ f p = f q} := rfl

@[simp, grind =]
theorem mem_selfIntersectionSet_iff {f : L → Y} {p : L} :
    p ∈ selfIntersectionSet f ↔ ∃ q : L, q ≠ p ∧ f p = f q := Iff.rfl

/-- A map has empty self-intersection locus if and only if it is injective. -/
theorem selfIntersectionSet_eq_empty_iff_injective {f : L → Y} :
    selfIntersectionSet f = ∅ ↔ Function.Injective f := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h p q hpq ↦ ?_, fun hinj p ⟨q, hqp, hpq⟩ ↦ hqp (hinj hpq.symm)⟩
  by_contra hne
  exact h p ⟨q, Ne.symm hne, hpq⟩

/-- An injective map has empty self-intersection locus. -/
theorem selfIntersectionSet_eq_empty_of_injective {f : L → Y} (hf : Function.Injective f) :
    selfIntersectionSet f = ∅ :=
  selfIntersectionSet_eq_empty_iff_injective.2 hf

/-- Post-composing with an injective map preserves the ordered self-intersection locus. -/
theorem selfIntersectionSet_comp_left_of_injective {f : L → Y} {g : Y → Z}
    (hg : Function.Injective g) :
    selfIntersectionSet (g ∘ f) = selfIntersectionSet f := by
  ext p
  simp only [mem_selfIntersectionSet_iff, Function.comp_apply, hg.eq_iff]

/-- Pre-composing with a bijection pulls back the ordered self-intersection locus. -/
theorem selfIntersectionSet_comp_equiv (e : L' ≃ L) (f : L → Y) :
    selfIntersectionSet (f ∘ e) = e ⁻¹' selfIntersectionSet f := by
  ext p
  simp only [mem_selfIntersectionSet_iff, Set.mem_preimage, Function.comp_apply]
  refine ⟨fun ⟨q, hqp, hpq⟩ ↦ ⟨e q, e.injective.ne hqp, hpq⟩, fun ⟨q, hqp, hpq⟩ ↦ ?_⟩
  exact ⟨e.symm q, fun h ↦ hqp (by simpa using congrArg e h), by simpa using hpq⟩

/-- A source bijection maps the self-intersection locus of `f ∘ e` onto that of `f`. -/
theorem image_equiv_selfIntersectionSet_comp (e : L' ≃ L) (f : L → Y) :
    e '' selfIntersectionSet (f ∘ e) = selfIntersectionSet f := by
  rw [selfIntersectionSet_comp_equiv, Set.image_preimage_eq _ e.surjective]

/-- The geometric self-intersection image is invariant under reparametrization by a bijection. -/
theorem image_selfIntersectionSet_comp_equiv (e : L' ≃ L) (f : L → Y) :
    (f ∘ e) '' selfIntersectionSet (f ∘ e) = f '' selfIntersectionSet f := by
  rw [Set.image_comp, image_equiv_selfIntersectionSet_comp]

/-- Post-composing with an injective map transforms the geometric self-intersection image by `g`. -/
theorem image_comp_left_selfIntersectionSet_of_injective {f : L → Y} {g : Y → Z}
    (hg : Function.Injective g) :
    (g ∘ f) '' selfIntersectionSet (g ∘ f) = g '' (f '' selfIntersectionSet f) := by
  rw [selfIntersectionSet_comp_left_of_injective hg, Set.image_comp]

/-- A map $f \colon L \to Y$ has **simple double points** if every fiber of $f$ has cardinality at
most $2$ (no triple or higher self-intersections). -/
def HasSimpleDoublePoints (f : L → Y) : Prop :=
  ∀ p q r : L, f p = f q → f p = f r → p = q ∨ p = r ∨ q = r

theorem hasSimpleDoublePoints_def (f : L → Y) :
    HasSimpleDoublePoints f =
      ∀ p q r : L, f p = f q → f p = f r → p = q ∨ p = r ∨ q = r := rfl

theorem hasSimpleDoublePoints_iff {f : L → Y} :
    HasSimpleDoublePoints f ↔
      ∀ p q r : L, f p = f q → f p = f r → p = q ∨ p = r ∨ q = r := Iff.rfl

/-- Every injective map vacuously has simple double points. -/
theorem HasSimpleDoublePoints.of_injective {f : L → Y} (hf : Function.Injective f) :
    HasSimpleDoublePoints f :=
  fun _ _ _ hpq _ ↦ Or.inl (hf hpq)

/-- Post-composition with an injective map preserves and reflects simple double points. -/
theorem hasSimpleDoublePoints_comp_left_iff {f : L → Y} {g : Y → Z}
    (hg : Function.Injective g) :
    HasSimpleDoublePoints (g ∘ f) ↔ HasSimpleDoublePoints f := by
  simp only [HasSimpleDoublePoints, Function.comp_apply, hg.eq_iff]

/-- Pre-composition with a bijection preserves and reflects simple double points. -/
theorem hasSimpleDoublePoints_comp_equiv_iff (e : L' ≃ L) (f : L → Y) :
    HasSimpleDoublePoints (f ∘ e) ↔ HasSimpleDoublePoints f := by
  refine ⟨fun h p q r hpq hpr ↦ ?_, fun h p q r hpq hpr ↦ ?_⟩
  · rcases h (e.symm p) (e.symm q) (e.symm r) (by simpa using hpq) (by simpa using hpr) with
      h1 | h2 | h3
    · exact Or.inl (e.symm.injective h1)
    · exact Or.inr (Or.inl (e.symm.injective h2))
    · exact Or.inr (Or.inr (e.symm.injective h3))
  · rcases h (e p) (e q) (e r) hpq hpr with h1 | h2 | h3
    · exact Or.inl (e.injective h1)
    · exact Or.inr (Or.inl (e.injective h2))
    · exact Or.inr (Or.inr (e.injective h3))

/-- When $f$ has simple double points, every point $p \in \mathrm{SInt}(f)$ has a unique partner
$q \neq p$ satisfying $f(p) = f(q)$. -/
theorem HasSimpleDoublePoints.existsUnique_partner {f : L → Y} (hf : HasSimpleDoublePoints f)
    {p : L} (hp : p ∈ selfIntersectionSet f) :
    ∃! q : L, q ≠ p ∧ f p = f q := by
  obtain ⟨q, hqp, hpq⟩ := hp
  refine ⟨q, ⟨hqp, hpq⟩, fun r ⟨hrp, hpr⟩ ↦ ?_⟩
  rcases hf p q r hpq hpr with rfl | rfl | hqr
  · exact absurd rfl hqp
  · exact absurd rfl hrp
  · exact hqr.symm

/-- The canonical fixed-point-free involution on `selfIntersectionSet f` exchanging each ordered
self-intersection point with its unique double-point partner. -/
noncomputable def HasSimpleDoublePoints.doublePointPartner {f : L → Y}
    (hf : HasSimpleDoublePoints f) :
    selfIntersectionSet f ≃ selfIntersectionSet f where
  toFun p :=
    ⟨Classical.choose (hf.existsUnique_partner p.2),
      ⟨p.1, (Classical.choose_spec (hf.existsUnique_partner p.2)).1.1.symm,
        (Classical.choose_spec (hf.existsUnique_partner p.2)).1.2.symm⟩⟩
  invFun p :=
    ⟨Classical.choose (hf.existsUnique_partner p.2),
      ⟨p.1, (Classical.choose_spec (hf.existsUnique_partner p.2)).1.1.symm,
        (Classical.choose_spec (hf.existsUnique_partner p.2)).1.2.symm⟩⟩
  left_inv p := by
    ext
    dsimp only
    have hq := (Classical.choose_spec (hf.existsUnique_partner p.2)).1
    have hpq : Classical.choose (hf.existsUnique_partner p.2) ∈ selfIntersectionSet f :=
      ⟨p.1, hq.1.symm, hq.2.symm⟩
    exact ((Classical.choose_spec (hf.existsUnique_partner hpq)).2 p.1 ⟨hq.1.symm, hq.2.symm⟩).symm
  right_inv p := by
    ext
    dsimp only
    have hq := (Classical.choose_spec (hf.existsUnique_partner p.2)).1
    have hpq : Classical.choose (hf.existsUnique_partner p.2) ∈ selfIntersectionSet f :=
      ⟨p.1, hq.1.symm, hq.2.symm⟩
    exact ((Classical.choose_spec (hf.existsUnique_partner hpq)).2 p.1 ⟨hq.1.symm, hq.2.symm⟩).symm

/-- The underlying point of `doublePointPartner p` is distinct from `p`. -/
theorem HasSimpleDoublePoints.doublePointPartner_val_ne {f : L → Y}
    (hf : HasSimpleDoublePoints f) (p : selfIntersectionSet f) :
    (hf.doublePointPartner p : L) ≠ p :=
  (Classical.choose_spec (hf.existsUnique_partner p.2)).1.1

/-- `doublePointPartner` has no fixed points. -/
theorem HasSimpleDoublePoints.doublePointPartner_ne {f : L → Y}
    (hf : HasSimpleDoublePoints f) (p : selfIntersectionSet f) :
    hf.doublePointPartner p ≠ p :=
  fun h ↦ hf.doublePointPartner_val_ne p (congrArg Subtype.val h)

/-- A self-intersection point and its partner share the same image under `f`. -/
theorem HasSimpleDoublePoints.apply_doublePointPartner {f : L → Y}
    (hf : HasSimpleDoublePoints f) (p : selfIntersectionSet f) :
    f (hf.doublePointPartner p) = f p :=
  (Classical.choose_spec (hf.existsUnique_partner p.2)).1.2.symm

/-- `doublePointPartner` is involutive. -/
theorem HasSimpleDoublePoints.doublePointPartner_involutive {f : L → Y}
    (hf : HasSimpleDoublePoints f) :
    Function.Involutive hf.doublePointPartner :=
  hf.doublePointPartner.left_inv

/-- Applying `doublePointPartner` twice recovers the original self-intersection point. -/
@[simp]
theorem HasSimpleDoublePoints.doublePointPartner_doublePointPartner {f : L → Y}
    (hf : HasSimpleDoublePoints f) (p : selfIntersectionSet f) :
    hf.doublePointPartner (hf.doublePointPartner p) = p :=
  hf.doublePointPartner_involutive p

/-- `doublePointPartner` is its own inverse equivalence. -/
@[simp]
theorem HasSimpleDoublePoints.doublePointPartner_symm {f : L → Y}
    (hf : HasSimpleDoublePoints f) :
    hf.doublePointPartner.symm = hf.doublePointPartner :=
  Equiv.ext fun _ ↦ rfl

/-- Any point of `selfIntersectionSet f` distinct from `p` with the same `f`-image equals
`doublePointPartner p`. -/
theorem HasSimpleDoublePoints.eq_doublePointPartner_of_ne_of_apply_eq {f : L → Y}
    (hf : HasSimpleDoublePoints f) {p q : selfIntersectionSet f}
    (hne : q ≠ p) (heq : f q = f p) :
    q = hf.doublePointPartner p := by
  ext
  exact (Classical.choose_spec (hf.existsUnique_partner p.2)).2 q.1
    ⟨fun h ↦ hne (Subtype.ext h), heq.symm⟩

/-- Two points of `selfIntersectionSet f` have the same image under `f` if and only if they are
equal or double-point partners. -/
theorem HasSimpleDoublePoints.doublePointPartner_apply_eq_iff {f : L → Y}
    (hf : HasSimpleDoublePoints f) {p q : selfIntersectionSet f} :
    f p = f q ↔ p = q ∨ p = hf.doublePointPartner q := by
  refine ⟨fun hpq ↦ ?_, fun h ↦ ?_⟩
  · by_cases h : p = q
    · exact Or.inl h
    · exact Or.inr (hf.eq_doublePointPartner_of_ne_of_apply_eq h hpq)
  · rcases h with rfl | rfl
    · rfl
    · exact hf.apply_doublePointPartner q

/-- For a map with simple double points and finite self-intersection locus, the ordered
self-intersection locus has exactly twice the cardinality of the geometric double-point set. -/
theorem HasSimpleDoublePoints.card_selfIntersectionSet_eq_two_mul {f : L → Y}
    (hf : HasSimpleDoublePoints f) (hfin : (selfIntersectionSet f).Finite) :
    Nat.card (selfIntersectionSet f) = 2 * Nat.card (f '' selfIntersectionSet f) := by
  classical
  have : Fintype (selfIntersectionSet f) := hfin.fintype
  have : Fintype (f '' selfIntersectionSet f) := (hfin.image f).fintype
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let π : selfIntersectionSet f → f '' selfIntersectionSet f := fun p ↦ ⟨f p, p.1, p.2, rfl⟩
  have hfib : ∀ y : f '' selfIntersectionSet f,
      (Finset.univ.filter (fun p : selfIntersectionSet f ↦ π p = y)).card = 2 := by
    rintro ⟨y, p₀, hp₀, rfl⟩
    let p : selfIntersectionSet f := ⟨p₀, hp₀⟩
    have hset : Finset.univ.filter (fun q : selfIntersectionSet f ↦ π q = π p) =
        {p, hf.doublePointPartner p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact (Subtype.ext_iff (a1 := π q) (a2 := π p)).trans hf.doublePointPartner_apply_eq_iff
    rw [hset, Finset.card_pair (hf.doublePointPartner_ne p).symm]
  calc
    Fintype.card (selfIntersectionSet f)
      = ∑ y ∈ (Finset.univ : Finset (f '' selfIntersectionSet f)),
          (Finset.univ.filter (fun p : selfIntersectionSet f ↦ π p = y)).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise
          (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
    _ = ∑ _y ∈ (Finset.univ : Finset (f '' selfIntersectionSet f)), 2 :=
        Finset.sum_congr rfl fun y _ ↦ hfib y
    _ = 2 * Fintype.card (f '' selfIntersectionSet f) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- For a map with simple double points and finite self-intersection locus, the cardinality of
`selfIntersectionSet f` is even. -/
theorem HasSimpleDoublePoints.even_card_selfIntersectionSet {f : L → Y}
    (hf : HasSimpleDoublePoints f) (hfin : (selfIntersectionSet f).Finite) :
    Even (Nat.card (selfIntersectionSet f)) :=
  ⟨Nat.card (f '' selfIntersectionSet f), by
    rw [hf.card_selfIntersectionSet_eq_two_mul hfin, two_mul]⟩

/-- For a map with simple double points and finite self-intersection locus, $2$ divides the
cardinality of `selfIntersectionSet f`. -/
theorem HasSimpleDoublePoints.two_dvd_card_selfIntersectionSet {f : L → Y}
    (hf : HasSimpleDoublePoints f) (hfin : (selfIntersectionSet f).Finite) :
    2 ∣ Nat.card (selfIntersectionSet f) :=
  ⟨Nat.card (f '' selfIntersectionSet f), hf.card_selfIntersectionSet_eq_two_mul hfin⟩

/-- For a map with simple double points and finite self-intersection locus, exact halving of
`Nat.card (selfIntersectionSet f)` recovers `Nat.card (f '' selfIntersectionSet f)`. -/
theorem HasSimpleDoublePoints.card_selfIntersectionSet_div_two {f : L → Y}
    (hf : HasSimpleDoublePoints f) (hfin : (selfIntersectionSet f).Finite) :
    Nat.card (selfIntersectionSet f) / 2 = Nat.card (f '' selfIntersectionSet f) := by
  rw [hf.card_selfIntersectionSet_eq_two_mul hfin, Nat.mul_div_right _ (by decide)]

end SelfIntersectionSet

/-! ### 2. Transverse self-intersections of Lagrangian immersions -/

section TransverseSelfIntersections

variable {F H' L E H Y : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  [TopologicalSpace L] [ChartedSpace H' L]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace Y] [ChartedSpace H Y]

/-- A map $f \colon L \to Y$ between charted spaces has **transverse self-intersections** if at
every pair of distinct points $p \neq q$ with $f(p) = f(q)$, the images of the manifold
differentials $df_p$ and $df_q$ span the ambient tangent space $T_{f(p)} Y$. -/
def HasTransverseSelfIntersections (J : ModelWithCorners ℝ F H')
    (I : ModelWithCorners ℝ E H) (f : L → Y) : Prop :=
  ∀ p q : L, p ≠ q → f p = f q →
    (mfderiv J I f p).range ⊔ (mfderiv J I f q).range = (⊤ : Submodule ℝ E)

theorem hasTransverseSelfIntersections_def (J : ModelWithCorners ℝ F H')
    (I : ModelWithCorners ℝ E H) (f : L → Y) :
    HasTransverseSelfIntersections J I f =
      ∀ p q : L, p ≠ q → f p = f q →
        (mfderiv J I f p).range ⊔ (mfderiv J I f q).range = (⊤ : Submodule ℝ E) := rfl

theorem hasTransverseSelfIntersections_iff {J : ModelWithCorners ℝ F H'}
    {I : ModelWithCorners ℝ E H} {f : L → Y} :
    HasTransverseSelfIntersections J I f ↔
      ∀ p q : L, p ≠ q → f p = f q →
        (mfderiv J I f p).range ⊔ (mfderiv J I f q).range = (⊤ : Submodule ℝ E) := Iff.rfl

/-- Every injective map vacuously has transverse self-intersections. -/
theorem HasTransverseSelfIntersections.of_injective {J : ModelWithCorners ℝ F H'}
    {I : ModelWithCorners ℝ E H} {f : L → Y} (hf : Function.Injective f) :
    HasTransverseSelfIntersections J I f :=
  fun _ _ hne heq ↦ absurd (hf heq) hne

section Reparametrization

variable {F' H'' L' : Type*}
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace H'']
  [TopologicalSpace L'] [ChartedSpace H'' L']
  {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ F' H''}
  {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}

/-- Pre-composing with a diffeomorphism of the source preserves and reflects transverse
self-intersections. -/
theorem hasTransverseSelfIntersections_comp_diffeomorph_iff (φ : L' ≃ₘ^n⟮K, J⟯ L)
    (hn : n ≠ 0) (f : L → Y) :
    HasTransverseSelfIntersections K I (f ∘ φ) ↔ HasTransverseSelfIntersections J I f := by
  have hrg : ∀ x : L',
      ((mfderiv K I (f ∘ φ) x).range : Submodule ℝ E) = (mfderiv J I f (φ x)).range :=
    fun x ↦ φ.range_mfderiv_comp_diffeomorph hn f x
  refine ⟨fun h p q hpq hfeq ↦ ?_, fun h p' q' hpq' hfeq ↦ ?_⟩
  · obtain ⟨p', hp'⟩ := φ.surjective p
    obtain ⟨q', hq'⟩ := φ.surjective q
    subst hp'; subst hq'
    have hsup := h p' q' (fun he ↦ hpq (congrArg φ he)) hfeq
    exact (congrArg₂ (· ⊔ ·) (hrg p') (hrg q')).symm.trans hsup
  · have hsup := h (φ p') (φ q') (φ.injective.ne hpq') hfeq
    exact (congrArg₂ (· ⊔ ·) (hrg p') (hrg q')).trans hsup

end Reparametrization

section TargetTransport

variable {E₂ H₂ Y₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  [TopologicalSpace Y₂] [ChartedSpace H₂ Y₂]
  {J : ModelWithCorners ℝ F H'} {I : ModelWithCorners ℝ E H} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {n : ℕ∞ω}

private theorem sup_map_eq_top_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (W₁ W₂ : Submodule ℝ V) :
    W₁.map e.toLinearMap ⊔ W₂.map e.toLinearMap = ⊤ ↔ W₁ ⊔ W₂ = ⊤ := by
  rw [← Submodule.map_sup, Submodule.eq_top_iff', Submodule.eq_top_iff']
  refine ⟨fun h x ↦ ?_, fun h y ↦
    Submodule.mem_map.2 ⟨e.symm y, h (e.symm y), e.apply_symm_apply y⟩⟩
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 (h (e x))
  exact e.injective hzx ▸ hz

private theorem range_mfderiv_diffeomorph_comp_eq (ψ : Y ≃ₘ^n⟮I, I₂⟯ Y₂) (hn : n ≠ 0)
    (f : L → Y) {x : L} {y : Y} (hy : f x = y) :
    ((mfderiv J I₂ (ψ ∘ f) x).range : Submodule ℝ E₂) =
      ((mfderiv J I f x).range : Submodule ℝ E).map
        ((ψ.mfderivToContinuousLinearEquiv hn y).toLinearEquiv : E ≃ₗ[ℝ] E₂).toLinearMap := by
  subst hy
  exact ψ.range_mfderiv_diffeomorph_comp hn f x

/-- Post-composing with a diffeomorphism of the target preserves and reflects transverse
self-intersections. -/
theorem hasTransverseSelfIntersections_diffeomorph_comp_iff (ψ : Y ≃ₘ^n⟮I, I₂⟯ Y₂)
    (hn : n ≠ 0) (f : L → Y) :
    HasTransverseSelfIntersections J I₂ (ψ ∘ f) ↔ HasTransverseSelfIntersections J I f := by
  refine ⟨fun h p q hpq hfeq ↦ ?_, fun h p q hpq hψeq ↦ ?_⟩
  · have hsup := h p q hpq (congrArg ψ hfeq)
    have h1 := range_mfderiv_diffeomorph_comp_eq (J := J) ψ hn f hfeq
    have h2 := range_mfderiv_diffeomorph_comp_eq (J := J) ψ hn f (rfl : f q = f q)
    let e : E ≃ₗ[ℝ] E₂ := (ψ.mfderivToContinuousLinearEquiv hn (f q)).toLinearEquiv
    exact (sup_map_eq_top_iff e ((mfderiv J I f p).range : Submodule ℝ E)
      ((mfderiv J I f q).range : Submodule ℝ E)).1 ((congrArg₂ (· ⊔ ·) h1 h2).symm.trans hsup)
  · have hfeq : f p = f q := ψ.injective hψeq
    have hsup := h p q hpq hfeq
    have h1 := range_mfderiv_diffeomorph_comp_eq (J := J) ψ hn f hfeq
    have h2 := range_mfderiv_diffeomorph_comp_eq (J := J) ψ hn f (rfl : f q = f q)
    let e : E ≃ₗ[ℝ] E₂ := (ψ.mfderivToContinuousLinearEquiv hn (f q)).toLinearEquiv
    exact (congrArg₂ (· ⊔ ·) h1 h2).trans
      ((sup_map_eq_top_iff e ((mfderiv J I f p).range : Submodule ℝ E)
        ((mfderiv J I f q).range : Submodule ℝ E)).2 hsup)

end TargetTransport

/-- In a finite-dimensional symplectic vector space, two Lagrangian subspaces whose sum is the
whole space are complementary (`IsCompl`). -/
theorem SymplecticForm.IsLagrangian.isCompl_of_sup_eq_top {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {σ₀ : SymplecticForm V}
    {W₁ W₂ : Submodule ℝ V} (h₁ : σ₀.IsLagrangian W₁) (h₂ : σ₀.IsLagrangian W₂)
    (hsup : W₁ ⊔ W₂ = ⊤) :
    IsCompl W₁ W₂ := by
  have hd₁ : 2 * finrank ℝ W₁ = finrank ℝ V := h₁.two_mul_finrank
  have hd₂ : 2 * finrank ℝ W₂ = finrank ℝ V := h₂.two_mul_finrank
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [hsup, finrank_top] at hmod
  have hinf : W₁ ⊓ W₂ = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  exact ⟨disjoint_iff.2 hinf, codisjoint_iff.2 hsup⟩

/-- At any transverse self-intersection $f(p) = f(q)$ ($p \neq q$) of a Lagrangian immersion into
a finite-dimensional manifold with a nondegenerate two-form, the two tangent images
$\mathrm{im}(df_p)$ and $\mathrm{im}(df_q)$ are complementary Lagrangian subspaces of
$T_{f(p)} Y$. -/
theorem SmoothTwoForm.IsNondegenerate.IsLagrangianImmersion.isCompl_range_mfderiv_of_transverse
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    {J : ModelWithCorners ℝ F H'} {σ : SmoothTwoForm I Y} {hσ : σ.IsNondegenerate} {f : L → Y}
    (hf : hσ.IsLagrangianImmersion J f) (htrans : HasTransverseSelfIntersections J I f)
    {p q : L} (hpq : p ≠ q) (hfeq : f p = f q) :
    IsCompl (mfderiv J I f p).range (mfderiv J I f q).range := by
  have hLp : (hσ.symplecticFormAt (f q)).IsLagrangian
      (LinearMap.range (mfderiv J I f p).toLinearMap) := by
    rw [← hfeq]
    exact SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1 hf.isLagrangianMap p
  have hLq : (hσ.symplecticFormAt (f q)).IsLagrangian
      (LinearMap.range (mfderiv J I f q).toLinearMap) :=
    SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1 hf.isLagrangianMap q
  exact SymplecticForm.IsLagrangian.isCompl_of_sup_eq_top hLp hLq (htrans p q hpq hfeq)

end TransverseSelfIntersections

section DisjointUnionMFDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F H' L₁ L₂ E H Y : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 F H'}
  [TopologicalSpace L₁] [ChartedSpace H' L₁]
  [TopologicalSpace L₂] [ChartedSpace H' L₂]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace Y] [ChartedSpace H Y]

private theorem writtenInExtChartAt_sumElim_inl (f₁ : L₁ → Y) (f₂ : L₂ → Y) (q : L₁) :
    writtenInExtChartAt J I (Sum.inl q) (Sum.elim f₁ f₂) = writtenInExtChartAt J I q f₁ := by
  funext a
  simp only [writtenInExtChartAt, extChartAt, Function.comp_apply, Sum.elim_inl,
    ChartedSpace.sum_chartAt_inl]
  rfl

private theorem writtenInExtChartAt_sumElim_inr (f₁ : L₁ → Y) (f₂ : L₂ → Y) (p : L₂) :
    writtenInExtChartAt J I (Sum.inr p) (Sum.elim f₁ f₂) = writtenInExtChartAt J I p f₂ := by
  funext a
  simp only [writtenInExtChartAt, extChartAt, Function.comp_apply, Sum.elim_inr,
    ChartedSpace.sum_chartAt_inr]
  rfl

/-- `Sum.elim f₁ f₂` is manifold-differentiable at `Sum.inl q` if and only if `f₁` is
manifold-differentiable at `q`. -/
@[simp]
theorem mdifferentiableAt_sumElim_inl_iff {f₁ : L₁ → Y} {f₂ : L₂ → Y} {q : L₁} :
    MDifferentiableAt J I (Sum.elim f₁ f₂) (Sum.inl q) ↔ MDifferentiableAt J I f₁ q := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff, writtenInExtChartAt_sumElim_inl,
    extChartAt_inl_apply]
  exact and_congr (Topology.IsOpenEmbedding.inl.continuousAt_iff.symm) Iff.rfl

/-- `Sum.elim f₁ f₂` is manifold-differentiable at `Sum.inr p` if and only if `f₂` is
manifold-differentiable at `p`. -/
@[simp]
theorem mdifferentiableAt_sumElim_inr_iff {f₁ : L₁ → Y} {f₂ : L₂ → Y} {p : L₂} :
    MDifferentiableAt J I (Sum.elim f₁ f₂) (Sum.inr p) ↔ MDifferentiableAt J I f₂ p := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff, writtenInExtChartAt_sumElim_inr,
    extChartAt_inr_apply]
  exact and_congr (Topology.IsOpenEmbedding.inr.continuousAt_iff.symm) Iff.rfl

/-- On a disjoint union `L₁ ⊕ L₂` of charted spaces sharing a model with corners `J`, the manifold
differential of `Sum.elim f₁ f₂` at `Sum.inl q` equals that of `f₁` at `q`. -/
theorem mfderiv_sumElim_inl (f₁ : L₁ → Y) (f₂ : L₂ → Y) (q : L₁) :
    mfderiv J I (Sum.elim f₁ f₂) (Sum.inl q) = mfderiv J I f₁ q := by
  by_cases h : MDifferentiableAt J I f₁ q
  · have h' : MDifferentiableAt J I (Sum.elim f₁ f₂) (Sum.inl q) :=
      mdifferentiableAt_sumElim_inl_iff.2 h
    simp only [mfderiv, h, h', ↓reduceIte, writtenInExtChartAt_sumElim_inl, extChartAt_inl_apply]
    rfl
  · have h' : ¬ MDifferentiableAt J I (Sum.elim f₁ f₂) (Sum.inl q) :=
      fun h0 ↦ h (mdifferentiableAt_sumElim_inl_iff.1 h0)
    simp only [mfderiv, h, h', ↓reduceIte]
    rfl

/-- On a disjoint union `L₁ ⊕ L₂` of charted spaces sharing a model with corners `J`, the manifold
differential of `Sum.elim f₁ f₂` at `Sum.inr p` equals that of `f₂` at `p`. -/
theorem mfderiv_sumElim_inr (f₁ : L₁ → Y) (f₂ : L₂ → Y) (p : L₂) :
    mfderiv J I (Sum.elim f₁ f₂) (Sum.inr p) = mfderiv J I f₂ p := by
  by_cases h : MDifferentiableAt J I f₂ p
  · have h' : MDifferentiableAt J I (Sum.elim f₁ f₂) (Sum.inr p) :=
      mdifferentiableAt_sumElim_inr_iff.2 h
    simp only [mfderiv, h, h', ↓reduceIte, writtenInExtChartAt_sumElim_inr, extChartAt_inr_apply]
    rfl
  · have h' : ¬ MDifferentiableAt J I (Sum.elim f₁ f₂) (Sum.inr p) :=
      fun h0 ↦ h (mdifferentiableAt_sumElim_inr_iff.1 h0)
    simp only [mfderiv, h, h', ↓reduceIte]
    rfl

end DisjointUnionMFDeriv

/-! ### 3. Signed self-intersection formula and double-point parity in dimension $4k$ -/

section SignedSelfIntersection

/-- Twice the topological signed self-intersection number of a $2k$-dimensional Lagrangian
immersion $f \colon L^{2k} \to Y^{4k}$, given by $2J(f) = f_*[L]\cdot f_*[L] - (-1)^k \chi(L)$. -/
def twoSignedSelfIntersection (k : ℕ) (selfIntHomology eulerChar : ℤ) : ℤ :=
  selfIntHomology - (-1 : ℤ) ^ k * eulerChar

theorem twoSignedSelfIntersection_def (k : ℕ) (selfIntHomology eulerChar : ℤ) :
    twoSignedSelfIntersection k selfIntHomology eulerChar =
      selfIntHomology - (-1 : ℤ) ^ k * eulerChar := rfl

/-- `twoSignedSelfIntersection` vanishes if and only if the homological self-intersection equals
$(-1)^k \chi(L)$. -/
theorem twoSignedSelfIntersection_eq_zero_iff (k : ℕ) (selfIntHomology eulerChar : ℤ) :
    twoSignedSelfIntersection k selfIntHomology eulerChar = 0 ↔
      selfIntHomology = (-1 : ℤ) ^ k * eulerChar :=
  sub_eq_zero

/-- For an embedded Lagrangian satisfying $f_*[L] \cdot f_*[L] = (-1)^k \chi(L)$,
`twoSignedSelfIntersection` vanishes. -/
@[simp]
theorem twoSignedSelfIntersection_self (k : ℕ) (eulerChar : ℤ) :
    twoSignedSelfIntersection k ((-1 : ℤ) ^ k * eulerChar) eulerChar = 0 :=
  sub_self _

/-- Evaluation of `twoSignedSelfIntersection` when `k` is even. -/
theorem twoSignedSelfIntersection_of_even {k : ℕ} (hk : Even k)
    (selfIntHomology eulerChar : ℤ) :
    twoSignedSelfIntersection k selfIntHomology eulerChar = selfIntHomology - eulerChar := by
  simp [twoSignedSelfIntersection, hk.neg_one_pow]

/-- Evaluation of `twoSignedSelfIntersection` when `k` is odd. -/
theorem twoSignedSelfIntersection_of_odd {k : ℕ} (hk : Odd k)
    (selfIntHomology eulerChar : ℤ) :
    twoSignedSelfIntersection k selfIntHomology eulerChar = selfIntHomology + eulerChar := by
  simp [twoSignedSelfIntersection, hk.neg_one_pow, sub_neg_eq_add]

/-- The graded self-intersection sign $(-1)^{k + \mathrm{deg}} \in \{\pm 1\}$ contributed by a
transverse self-intersection point of degree $\mathrm{deg} \in \mathbb{Z}$ for a $2k$-dimensional
Lagrangian immersion in a $4k$-dimensional symplectic manifold. -/
def gradedSelfIntersectionSign (k : ℕ) (deg : ℤ) : ℤ :=
  (-1 : ℤ) ^ k * (deg.negOnePow : ℤ)

theorem gradedSelfIntersectionSign_def (k : ℕ) (deg : ℤ) :
    gradedSelfIntersectionSign k deg = (-1 : ℤ) ^ k * (deg.negOnePow : ℤ) := rfl

/-- For a nonnegative integer degree $d \in \mathbb{N}$, `gradedSelfIntersectionSign k d` equals
$(-1)^{k + d}$. -/
@[simp]
theorem gradedSelfIntersectionSign_of_nat (k d : ℕ) :
    gradedSelfIntersectionSign k (d : ℤ) = (-1 : ℤ) ^ (k + d) := by
  rw [gradedSelfIntersectionSign_def, Int.coe_negOnePow_natCast, pow_add]

/-- An even-degree self-intersection point contributes $(-1)^k$. -/
theorem gradedSelfIntersectionSign_even (k : ℕ) {deg : ℤ} (hdeg : Even deg) :
    gradedSelfIntersectionSign k deg = (-1 : ℤ) ^ k := by
  rw [gradedSelfIntersectionSign_def, Int.negOnePow_even deg hdeg, Units.val_one, mul_one]

/-- An odd-degree self-intersection point contributes $-(-1)^k$. -/
theorem gradedSelfIntersectionSign_odd (k : ℕ) {deg : ℤ} (hdeg : Odd deg) :
    gradedSelfIntersectionSign k deg = -((-1 : ℤ) ^ k) := by
  rw [gradedSelfIntersectionSign_def, Int.negOnePow_odd deg hdeg, Units.val_neg, Units.val_one,
    mul_neg_one]

/-- Every graded self-intersection sign equals $1$ or $-1$. -/
theorem gradedSelfIntersectionSign_eq_one_or_neg_one (k : ℕ) (deg : ℤ) :
    gradedSelfIntersectionSign k deg = 1 ∨ gradedSelfIntersectionSign k deg = -1 := by
  rcases Nat.even_or_odd k with hk | hk <;> rcases Int.even_or_odd deg with hd | hd
  · exact Or.inl (by rw [gradedSelfIntersectionSign_even k hd, hk.neg_one_pow])
  · exact Or.inr (by rw [gradedSelfIntersectionSign_odd k hd, hk.neg_one_pow])
  · exact Or.inr (by rw [gradedSelfIntersectionSign_even k hd, hk.neg_one_pow])
  · exact Or.inl (by rw [gradedSelfIntersectionSign_odd k hd, hk.neg_one_pow, neg_neg])

/-- Every graded self-intersection sign has absolute value $1$. -/
@[simp]
theorem abs_gradedSelfIntersectionSign (k : ℕ) (deg : ℤ) :
    |gradedSelfIntersectionSign k deg| = 1 := by
  rcases gradedSelfIntersectionSign_eq_one_or_neg_one k deg with h | h <;> simp [h]

/-- Multiplying `gradedSelfIntersectionSign k deg` by $(-1)^k$ isolates $(-1)^{\mathrm{deg}}$. -/
@[simp]
theorem mul_gradedSelfIntersectionSign_self (k : ℕ) (deg : ℤ) :
    (-1 : ℤ) ^ k * gradedSelfIntersectionSign k deg = (deg.negOnePow : ℤ) := by
  rw [gradedSelfIntersectionSign_def, ← mul_assoc, ← pow_add, ← two_mul,
    (even_two_mul k).neg_one_pow, one_mul]

/-- Under the Seidel grading duality $d_1 + d_2 = 2k$ in ambient dimension $4k$, the two branches
of a double point have the same evenness. -/
theorem even_iff_even_of_add_eq_two_mul {k : ℕ} {d₁ d₂ : ℤ} (h : d₁ + d₂ = 2 * (k : ℤ)) :
    Even d₁ ↔ Even d₂ :=
  Int.even_add.1 ⟨(k : ℤ), by linarith⟩

/-- Under the Seidel grading duality $d_1 + d_2 = 2k$ in ambient dimension $4k$, the two branches
of a double point have the same oddness. -/
theorem odd_iff_odd_of_add_eq_two_mul {k : ℕ} {d₁ d₂ : ℤ} (h : d₁ + d₂ = 2 * (k : ℤ)) :
    Odd d₁ ↔ Odd d₂ := by
  rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd, even_iff_even_of_add_eq_two_mul h]

/-- Under the Seidel grading duality $d_1 + d_2 = 2k$ in ambient dimension $4k$, both branches of
a double point contribute the same graded self-intersection sign. -/
theorem gradedSelfIntersectionSign_eq_of_add_eq_two_mul {k : ℕ} {d₁ d₂ : ℤ}
    (h : d₁ + d₂ = 2 * (k : ℤ)) :
    gradedSelfIntersectionSign k d₁ = gradedSelfIntersectionSign k d₂ := by
  rcases Int.even_or_odd d₁ with hd₁ | hd₁
  · rw [gradedSelfIntersectionSign_even k hd₁,
      gradedSelfIntersectionSign_even k ((even_iff_even_of_add_eq_two_mul h).1 hd₁)]
  · rw [gradedSelfIntersectionSign_odd k hd₁,
      gradedSelfIntersectionSign_odd k ((odd_iff_odd_of_add_eq_two_mul h).1 hd₁)]

section ParityDecomposition

variable {ι : Type*}

/-- The subset of even-degree elements in a finite set `D` with integer grading `deg`. -/
def evenDoublePoints (D : Finset ι) (deg : ι → ℤ) : Finset ι :=
  D.filter (fun p ↦ Even (deg p))

/-- The subset of odd-degree elements in a finite set `D` with integer grading `deg`. -/
def oddDoublePoints (D : Finset ι) (deg : ι → ℤ) : Finset ι :=
  D.filter (fun p ↦ Odd (deg p))

/-- The signed self-intersection sum $\sum_{p \in D} (-1)^{k + \mathrm{deg}(p)}$ over a finite
graded set `D`. -/
def signedDoublePointSum (k : ℕ) (D : Finset ι) (deg : ι → ℤ) : ℤ :=
  ∑ p ∈ D, gradedSelfIntersectionSign k (deg p)

theorem evenDoublePoints_def (D : Finset ι) (deg : ι → ℤ) :
    evenDoublePoints D deg = D.filter (fun p ↦ Even (deg p)) := rfl

theorem oddDoublePoints_def (D : Finset ι) (deg : ι → ℤ) :
    oddDoublePoints D deg = D.filter (fun p ↦ Odd (deg p)) := rfl

theorem signedDoublePointSum_def (k : ℕ) (D : Finset ι) (deg : ι → ℤ) :
    signedDoublePointSum k D deg = ∑ p ∈ D, gradedSelfIntersectionSign k (deg p) := rfl

@[simp, grind =]
theorem mem_evenDoublePoints_iff {D : Finset ι} {deg : ι → ℤ} {p : ι} :
    p ∈ evenDoublePoints D deg ↔ p ∈ D ∧ Even (deg p) := Finset.mem_filter

@[simp, grind =]
theorem mem_oddDoublePoints_iff {D : Finset ι} {deg : ι → ℤ} {p : ι} :
    p ∈ oddDoublePoints D deg ↔ p ∈ D ∧ Odd (deg p) := Finset.mem_filter

/-- Even and odd double points are disjoint. -/
theorem disjoint_evenDoublePoints_oddDoublePoints (D : Finset ι) (deg : ι → ℤ) :
    Disjoint (evenDoublePoints D deg) (oddDoublePoints D deg) :=
  Finset.disjoint_left.2 fun _ hpe hpo ↦
    (Int.not_even_iff_odd.2 (mem_oddDoublePoints_iff.1 hpo).2) (mem_evenDoublePoints_iff.1 hpe).2

/-- Even and odd double points partition `D`. -/
theorem evenDoublePoints_union_oddDoublePoints [DecidableEq ι] (D : Finset ι) (deg : ι → ℤ) :
    evenDoublePoints D deg ∪ oddDoublePoints D deg = D := by
  ext p
  simp only [Finset.mem_union, mem_evenDoublePoints_iff, mem_oddDoublePoints_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
  rcases Int.even_or_odd (deg p) with he | ho
  · exact Or.inl ⟨hp, he⟩
  · exact Or.inr ⟨hp, ho⟩

/-- The total cardinality of `D` is the sum of its even and odd cardinalities. -/
theorem card_evenDoublePoints_add_card_oddDoublePoints (D : Finset ι) (deg : ι → ℤ) :
    (evenDoublePoints D deg).card + (oddDoublePoints D deg).card = D.card := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_evenDoublePoints_oddDoublePoints D deg),
    evenDoublePoints_union_oddDoublePoints]

/-- Exact parity decomposition of the signed double-point sum:
$\sum_{p \in D} (-1)^{k + \mathrm{deg}(p)} = (-1)^k (|D_{\mathrm{even}}| - |D_{\mathrm{odd}}|)$.
-/
theorem signedDoublePointSum_eq (k : ℕ) (D : Finset ι) (deg : ι → ℤ) :
    signedDoublePointSum k D deg =
      (-1 : ℤ) ^ k *
        (((evenDoublePoints D deg).card : ℤ) - ((oddDoublePoints D deg).card : ℤ)) := by
  classical
  rw [signedDoublePointSum_def]
  have hpart : D = evenDoublePoints D deg ∪ oddDoublePoints D deg :=
    (evenDoublePoints_union_oddDoublePoints D deg).symm
  conv_lhs => rw [hpart]
  rw [Finset.sum_union (disjoint_evenDoublePoints_oddDoublePoints D deg)]
  have heven : ∑ p ∈ evenDoublePoints D deg, gradedSelfIntersectionSign k (deg p) =
      ((evenDoublePoints D deg).card : ℤ) * (-1 : ℤ) ^ k := by
    rw [Finset.sum_congr rfl fun p hp ↦
      gradedSelfIntersectionSign_even k (mem_evenDoublePoints_iff.1 hp).2,
      Finset.sum_const, nsmul_eq_mul]
  have hodd : ∑ p ∈ oddDoublePoints D deg, gradedSelfIntersectionSign k (deg p) =
      -((oddDoublePoints D deg).card : ℤ) * (-1 : ℤ) ^ k := by
    rw [Finset.sum_congr rfl fun p hp ↦
      gradedSelfIntersectionSign_odd k (mem_oddDoublePoints_iff.1 hp).2,
      Finset.sum_const, nsmul_eq_mul, mul_neg, neg_mul]
  rw [heven, hodd]
  ring

/-- Multiplying the signed double-point sum by $(-1)^k$ yields the difference between the even and
odd double-point counts. -/
theorem neg_one_pow_mul_signedDoublePointSum (k : ℕ) (D : Finset ι) (deg : ι → ℤ) :
    (-1 : ℤ) ^ k * signedDoublePointSum k D deg =
      ((evenDoublePoints D deg).card : ℤ) - ((oddDoublePoints D deg).card : ℤ) := by
  rw [signedDoublePointSum_eq, ← mul_assoc, ← pow_add, ← two_mul,
    (even_two_mul k).neg_one_pow, one_mul]

/-- Exact even-count formula:
$2 |D_{\mathrm{even}}| = |D| + (-1)^k \sum_{p \in D} (-1)^{k + \mathrm{deg}(p)}$. -/
theorem two_mul_card_evenDoublePoints (k : ℕ) (D : Finset ι) (deg : ι → ℤ) :
    2 * ((evenDoublePoints D deg).card : ℤ) =
      (D.card : ℤ) + (-1 : ℤ) ^ k * signedDoublePointSum k D deg := by
  have hsum : ((evenDoublePoints D deg).card : ℤ) + ((oddDoublePoints D deg).card : ℤ) =
      (D.card : ℤ) := by
    exact_mod_cast card_evenDoublePoints_add_card_oddDoublePoints D deg
  linarith [neg_one_pow_mul_signedDoublePointSum k D deg]

/-- Exact odd-count formula:
$2 |D_{\mathrm{odd}}| = |D| - (-1)^k \sum_{p \in D} (-1)^{k + \mathrm{deg}(p)}$. -/
theorem two_mul_card_oddDoublePoints (k : ℕ) (D : Finset ι) (deg : ι → ℤ) :
    2 * ((oddDoublePoints D deg).card : ℤ) =
      (D.card : ℤ) - (-1 : ℤ) ^ k * signedDoublePointSum k D deg := by
  have hsum : ((evenDoublePoints D deg).card : ℤ) + ((oddDoublePoints D deg).card : ℤ) =
      (D.card : ℤ) := by
    exact_mod_cast card_evenDoublePoints_add_card_oddDoublePoints D deg
  linarith [neg_one_pow_mul_signedDoublePointSum k D deg]

private theorem abs_neg_one_pow_mul (k : ℕ) (z : ℤ) : |(-1 : ℤ) ^ k * z| = |z| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The signed double-point sum is bounded in absolute value by the total number of double
points. -/
theorem abs_signedDoublePointSum_le_card (k : ℕ) (D : Finset ι) (deg : ι → ℤ) :
    |signedDoublePointSum k D deg| ≤ (D.card : ℤ) := by
  have h1 := two_mul_card_evenDoublePoints k D deg
  have h2 := two_mul_card_oddDoublePoints k D deg
  have h3 : (0 : ℤ) ≤ 2 * ((evenDoublePoints D deg).card : ℤ) := by positivity
  have h4 : (0 : ℤ) ≤ 2 * ((oddDoublePoints D deg).card : ℤ) := by positivity
  rw [← abs_neg_one_pow_mul k, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Natural-number form of `abs_signedDoublePointSum_le_card`. -/
theorem natAbs_signedDoublePointSum_le_card (k : ℕ) (D : Finset ι) (deg : ι → ℤ) :
    (signedDoublePointSum k D deg).natAbs ≤ D.card := by
  have h := abs_signedDoublePointSum_le_card k D deg
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- The excess $|D| - |J|$ over the signed sum is always even (excess double points arise in
cancelling even/odd pairs). -/
theorem even_card_sub_abs_signedDoublePointSum (k : ℕ) (D : Finset ι) (deg : ι → ℤ) :
    Even ((D.card : ℤ) - |signedDoublePointSum k D deg|) := by
  rw [← abs_neg_one_pow_mul k]
  rcases le_or_gt 0 ((-1 : ℤ) ^ k * signedDoublePointSum k D deg) with h | h
  · rw [abs_of_nonneg h]
    exact ⟨((oddDoublePoints D deg).card : ℤ), by
      linarith [two_mul_card_oddDoublePoints k D deg]⟩
  · rw [abs_of_neg h, sub_neg_eq_add]
    exact ⟨((evenDoublePoints D deg).card : ℤ), by
      linarith [two_mul_card_evenDoublePoints k D deg]⟩

/-- All double points have odd degree if and only if $(-1)^k J = -|D|$. -/
theorem card_evenDoublePoints_eq_zero_iff (k : ℕ) (D : Finset ι) (deg : ι → ℤ) :
    (evenDoublePoints D deg).card = 0 ↔
      (-1 : ℤ) ^ k * signedDoublePointSum k D deg = -(D.card : ℤ) := by
  have h := two_mul_card_evenDoublePoints k D deg
  refine ⟨fun he ↦ ?_, fun hJ ↦ ?_⟩
  · rw [he, Nat.cast_zero, mul_zero] at h; linarith
  · exact_mod_cast (show ((evenDoublePoints D deg).card : ℤ) = 0 by linarith)

/-- If there are no even double points, then $|D| = |J|$ and $(-1)^k J \le 0$. -/
theorem card_eq_natAbs_and_nonpos_of_card_evenDoublePoints_eq_zero (k : ℕ) (D : Finset ι)
    (deg : ι → ℤ) (he : (evenDoublePoints D deg).card = 0) :
    D.card = (signedDoublePointSum k D deg).natAbs ∧
      (-1 : ℤ) ^ k * signedDoublePointSum k D deg ≤ 0 := by
  have hJ := (card_evenDoublePoints_eq_zero_iff k D deg).1 he
  refine ⟨?_, by linarith⟩
  have habs : |signedDoublePointSum k D deg| = (D.card : ℤ) := by
    rw [← abs_neg_one_pow_mul k, hJ, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [Int.abs_eq_natAbs] at habs
  exact_mod_cast habs.symm

/-- All double points have even degree if and only if $(-1)^k J = |D|$. -/
theorem card_oddDoublePoints_eq_zero_iff (k : ℕ) (D : Finset ι) (deg : ι → ℤ) :
    (oddDoublePoints D deg).card = 0 ↔
      (-1 : ℤ) ^ k * signedDoublePointSum k D deg = (D.card : ℤ) := by
  have h := two_mul_card_oddDoublePoints k D deg
  refine ⟨fun ho ↦ ?_, fun hJ ↦ ?_⟩
  · rw [ho, Nat.cast_zero, mul_zero] at h; linarith
  · exact_mod_cast (show ((oddDoublePoints D deg).card : ℤ) = 0 by linarith)

/-- Excess-pair count theorem: if $(-1)^k J \le 0$ and $|D| = |J| + 2m$, then `D` contains
exactly $m$ even double points and $|J| + m$ odd double points. -/
theorem card_even_odd_of_nonpos_of_card_eq_add_two_mul (k m : ℕ) (D : Finset ι) (deg : ι → ℤ)
    (hnonpos : (-1 : ℤ) ^ k * signedDoublePointSum k D deg ≤ 0)
    (hcard : D.card = (signedDoublePointSum k D deg).natAbs + 2 * m) :
    (evenDoublePoints D deg).card = m ∧
      (oddDoublePoints D deg).card = (signedDoublePointSum k D deg).natAbs + m := by
  have hJ : (-1 : ℤ) ^ k * signedDoublePointSum k D deg =
      -((signedDoublePointSum k D deg).natAbs : ℤ) := by
    have h1 := abs_of_nonpos hnonpos
    rw [abs_neg_one_pow_mul, Int.abs_eq_natAbs] at h1
    linarith
  have hD : (D.card : ℤ) = ((signedDoublePointSum k D deg).natAbs : ℤ) + 2 * (m : ℤ) := by
    exact_mod_cast hcard
  have he := two_mul_card_evenDoublePoints k D deg
  have ho := two_mul_card_oddDoublePoints k D deg
  exact ⟨by exact_mod_cast (show ((evenDoublePoints D deg).card : ℤ) = (m : ℤ) by linarith),
    by exact_mod_cast (show ((oddDoublePoints D deg).card : ℤ) =
      ((signedDoublePointSum k D deg).natAbs : ℤ) + (m : ℤ) by linarith)⟩

/-- **Forced even double-point theorem**: if $(-1)^k J \le 0$ and $|D| = |J| + 2$, then `D` has
**exactly one** even double point and $|J| + 1$ odd double points. -/
theorem card_even_odd_of_nonpos_of_card_eq_add_two (k : ℕ) (D : Finset ι) (deg : ι → ℤ)
    (hnonpos : (-1 : ℤ) ^ k * signedDoublePointSum k D deg ≤ 0)
    (hcard : D.card = (signedDoublePointSum k D deg).natAbs + 2) :
    (evenDoublePoints D deg).card = 1 ∧
      (oddDoublePoints D deg).card = (signedDoublePointSum k D deg).natAbs + 1 :=
  card_even_odd_of_nonpos_of_card_eq_add_two_mul k 1 D deg hnonpos (by simpa using hcard)

end ParityDecomposition

section OrderedInvolution

variable {α β : Type*}

/-- Any finite set carrying a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involutive_ne {S : Finset α} {τ : α → α}
    (hmem : ∀ p ∈ S, τ p ∈ S) (hinv : ∀ p ∈ S, τ (τ p) = p) (hne : ∀ p ∈ S, τ p ≠ p) :
    Even S.card := by
  classical
  have hrec : ∀ n : ℕ, ∀ T : Finset α, T.card = n →
      (∀ p ∈ T, τ p ∈ T) → (∀ p ∈ T, τ (τ p) = p) → (∀ p ∈ T, τ p ≠ p) → Even T.card := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro T hcard hTmem hTinv hTne
      by_cases hneT : T.Nonempty
      · obtain ⟨p, hp⟩ := hneT
        let T' := (T.erase p).erase (τ p)
        have hτp_er : τ p ∈ T.erase p := Finset.mem_erase.2 ⟨hTne p hp, hTmem p hp⟩
        have hcard' : T'.card + 2 = T.card := by
          have h1 : T'.card + 1 = (T.erase p).card := Finset.card_erase_add_one hτp_er
          have h2 : (T.erase p).card + 1 = T.card := Finset.card_erase_add_one hp
          omega
        have hT'sub : T' ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hT'mem : ∀ q ∈ T', τ q ∈ T' := by
          intro q hq
          have hq1 := Finset.mem_erase.1 hq
          have hq2 := Finset.mem_erase.1 hq1.2
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hTmem q hq2.2⟩⟩
          · intro heq; exact hq2.1 (by rw [← hTinv q hq2.2, heq, hTinv p hp])
          · intro heq; exact hq1.1 (by rw [← hTinv q hq2.2, heq])
        rw [← hcard']
        exact (ih T'.card (by omega) T' rfl hT'mem
          (fun q hq ↦ hTinv q (hT'sub hq)) (fun q hq ↦ hTne q (hT'sub hq))).add even_two
      · rw [Finset.not_nonempty_iff_eq_empty.1 hneT, Finset.card_empty]
        exact Even.zero
  exact hrec S.card S rfl hmem hinv hne

/-- On a finite set `S` with a fixed-point-free involution `τ` satisfying the $4k$-dimensional
Seidel pairing law $\mathrm{deg}(\tau(p)) + \mathrm{deg}(p) = 2k$, the even subset has even
cardinality. -/
theorem even_card_evenDoublePoints_of_seidelPairing {k : ℕ} {S : Finset α} {τ : α → α}
    {deg : α → ℤ} (hmem : ∀ p ∈ S, τ p ∈ S) (hinv : ∀ p ∈ S, τ (τ p) = p)
    (hne : ∀ p ∈ S, τ p ≠ p) (hdeg : ∀ p ∈ S, deg (τ p) + deg p = 2 * (k : ℤ)) :
    Even (evenDoublePoints S deg).card :=
  even_card_of_involutive_ne
    (fun p hp ↦ mem_evenDoublePoints_iff.2
      ⟨hmem p (mem_evenDoublePoints_iff.1 hp).1,
        (even_iff_even_of_add_eq_two_mul (hdeg p (mem_evenDoublePoints_iff.1 hp).1)).2
          (mem_evenDoublePoints_iff.1 hp).2⟩)
    (fun p hp ↦ hinv p (mem_evenDoublePoints_iff.1 hp).1)
    (fun p hp ↦ hne p (mem_evenDoublePoints_iff.1 hp).1)

/-- On a finite set `S` with a fixed-point-free involution `τ` satisfying the $4k$-dimensional
Seidel pairing law $\mathrm{deg}(\tau(p)) + \mathrm{deg}(p) = 2k$, the odd subset has even
cardinality. -/
theorem even_card_oddDoublePoints_of_seidelPairing {k : ℕ} {S : Finset α} {τ : α → α}
    {deg : α → ℤ} (hmem : ∀ p ∈ S, τ p ∈ S) (hinv : ∀ p ∈ S, τ (τ p) = p)
    (hne : ∀ p ∈ S, τ p ≠ p) (hdeg : ∀ p ∈ S, deg (τ p) + deg p = 2 * (k : ℤ)) :
    Even (oddDoublePoints S deg).card :=
  even_card_of_involutive_ne
    (fun p hp ↦ mem_oddDoublePoints_iff.2
      ⟨hmem p (mem_oddDoublePoints_iff.1 hp).1,
        (odd_iff_odd_of_add_eq_two_mul (hdeg p (mem_oddDoublePoints_iff.1 hp).1)).2
          (mem_oddDoublePoints_iff.1 hp).2⟩)
    (fun p hp ↦ hinv p (mem_oddDoublePoints_iff.1 hp).1)
    (fun p hp ↦ hne p (mem_oddDoublePoints_iff.1 hp).1)

/-- On a finite set `S` with a fixed-point-free involution `τ` satisfying the $4k$-dimensional
Seidel pairing law $\mathrm{deg}(\tau(p)) + \mathrm{deg}(p) = 2k$, the signed self-intersection
sum over `S` is even. -/
theorem even_signedDoublePointSum_of_seidelPairing {k : ℕ} {S : Finset α} {τ : α → α}
    {deg : α → ℤ} (hmem : ∀ p ∈ S, τ p ∈ S) (hinv : ∀ p ∈ S, τ (τ p) = p)
    (hne : ∀ p ∈ S, τ p ≠ p) (hdeg : ∀ p ∈ S, deg (τ p) + deg p = 2 * (k : ℤ)) :
    Even (signedDoublePointSum k S deg) := by
  rw [signedDoublePointSum_eq]
  obtain ⟨e, he⟩ := even_card_evenDoublePoints_of_seidelPairing hmem hinv hne hdeg
  obtain ⟨o, ho⟩ := even_card_oddDoublePoints_of_seidelPairing hmem hinv hne hdeg
  refine ⟨(-1 : ℤ) ^ k * ((e : ℤ) - (o : ℤ)), ?_⟩
  have heZ : ((evenDoublePoints S deg).card : ℤ) = (e : ℤ) + (e : ℤ) := by exact_mod_cast he
  have hoZ : ((oddDoublePoints S deg).card : ℤ) = (o : ℤ) + (o : ℤ) := by exact_mod_cast ho
  rw [heZ, hoZ]
  ring

private theorem card_filter_eq_two_mul_of_twoToOne {S : Finset α} {D : Finset β}
    {π : α → β} {τ : α → α} {P : α → Prop} {Q : β → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hmaps : ∀ p ∈ S, π p ∈ D) (hsurj : ∀ d ∈ D, ∃ p ∈ S, π p = d)
    (hτmem : ∀ p ∈ S, τ p ∈ S) (hτne : ∀ p ∈ S, τ p ≠ p)
    (hπτ : ∀ p ∈ S, π (τ p) = π p)
    (hfib : ∀ p ∈ S, ∀ q ∈ S, π q = π p → q = p ∨ q = τ p)
    (hPQ : ∀ p ∈ S, P p ↔ Q (π p)) :
    (S.filter P).card = 2 * (D.filter Q).card := by
  classical
  have hmaps' : ∀ p ∈ S.filter P, π p ∈ D.filter Q := fun p hp ↦
    Finset.mem_filter.2 ⟨hmaps p (Finset.mem_filter.1 hp).1,
      (hPQ p (Finset.mem_filter.1 hp).1).1 (Finset.mem_filter.1 hp).2⟩
  have hcard_fib : ∀ d ∈ D.filter Q, ((S.filter P).filter (fun q ↦ π q = d)).card = 2 := by
    intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hdD, hQd⟩
    obtain ⟨p, hpS, rfl⟩ := hsurj d hdD
    have hPp : P p := (hPQ p hpS).2 hQd
    have hPτp : P (τ p) := (hPQ (τ p) (hτmem p hpS)).2 (by rwa [hπτ p hpS])
    have hset : (S.filter P).filter (fun q ↦ π q = π p) = {p, τ p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hqS, _⟩, hπq⟩
        exact hfib p hpS q hqS hπq
      · rintro (rfl | rfl)
        · exact ⟨⟨hpS, hPp⟩, rfl⟩
        · exact ⟨⟨hτmem p hpS, hPτp⟩, hπτ p hpS⟩
    rw [hset, Finset.card_pair (hτne p hpS).symm]
  calc
    (S.filter P).card
      = ∑ d ∈ D.filter Q, ((S.filter P).filter (fun q ↦ π q = d)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps'
    _ = ∑ _d ∈ D.filter Q, 2 := Finset.sum_congr rfl hcard_fib
    _ = 2 * (D.filter Q).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Under a 2-to-1 quotient `π : S → D` with partner involution `τ` and parity-compatible
gradings `deg` on `S` and `degD` on `D`, the number of even ordered self-intersection points in
`S` is twice the number of even geometric double points in `D`. -/
theorem card_evenDoublePoints_eq_two_mul_of_twoToOne {S : Finset α} {D : Finset β}
    {π : α → β} {τ : α → α} {deg : α → ℤ} {degD : β → ℤ}
    (hmaps : ∀ p ∈ S, π p ∈ D) (hsurj : ∀ d ∈ D, ∃ p ∈ S, π p = d)
    (hτmem : ∀ p ∈ S, τ p ∈ S) (hτne : ∀ p ∈ S, τ p ≠ p)
    (hπτ : ∀ p ∈ S, π (τ p) = π p)
    (hfib : ∀ p ∈ S, ∀ q ∈ S, π q = π p → q = p ∨ q = τ p)
    (hpar : ∀ p ∈ S, Even (deg p) ↔ Even (degD (π p))) :
    (evenDoublePoints S deg).card = 2 * (evenDoublePoints D degD).card :=
  card_filter_eq_two_mul_of_twoToOne hmaps hsurj hτmem hτne hπτ hfib hpar

/-- Under a 2-to-1 quotient `π : S → D` with partner involution `τ` and parity-compatible
gradings `deg` on `S` and `degD` on `D`, the number of odd ordered self-intersection points in
`S` is twice the number of odd geometric double points in `D`. -/
theorem card_oddDoublePoints_eq_two_mul_of_twoToOne {S : Finset α} {D : Finset β}
    {π : α → β} {τ : α → α} {deg : α → ℤ} {degD : β → ℤ}
    (hmaps : ∀ p ∈ S, π p ∈ D) (hsurj : ∀ d ∈ D, ∃ p ∈ S, π p = d)
    (hτmem : ∀ p ∈ S, τ p ∈ S) (hτne : ∀ p ∈ S, τ p ≠ p)
    (hπτ : ∀ p ∈ S, π (τ p) = π p)
    (hfib : ∀ p ∈ S, ∀ q ∈ S, π q = π p → q = p ∨ q = τ p)
    (hpar : ∀ p ∈ S, Even (deg p) ↔ Even (degD (π p))) :
    (oddDoublePoints S deg).card = 2 * (oddDoublePoints D degD).card :=
  card_filter_eq_two_mul_of_twoToOne hmaps hsurj hτmem hτne hπτ hfib fun p hp ↦ by
    rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd, hpar p hp]

/-- Under a 2-to-1 quotient `π : S → D` with partner involution `τ` and parity-compatible
gradings `deg` on `S` and `degD` on `D`, the signed self-intersection sum over the ordered locus
`S` equals twice the signed sum over the geometric double-point set `D`. -/
theorem signedDoublePointSum_eq_two_mul_of_twoToOne {k : ℕ} {S : Finset α} {D : Finset β}
    {π : α → β} {τ : α → α} {deg : α → ℤ} {degD : β → ℤ}
    (hmaps : ∀ p ∈ S, π p ∈ D) (hsurj : ∀ d ∈ D, ∃ p ∈ S, π p = d)
    (hτmem : ∀ p ∈ S, τ p ∈ S) (hτne : ∀ p ∈ S, τ p ≠ p)
    (hπτ : ∀ p ∈ S, π (τ p) = π p)
    (hfib : ∀ p ∈ S, ∀ q ∈ S, π q = π p → q = p ∨ q = τ p)
    (hpar : ∀ p ∈ S, Even (deg p) ↔ Even (degD (π p))) :
    signedDoublePointSum k S deg = 2 * signedDoublePointSum k D degD := by
  rw [signedDoublePointSum_eq, signedDoublePointSum_eq,
    card_evenDoublePoints_eq_two_mul_of_twoToOne hmaps hsurj hτmem hτne hπτ hfib hpar,
    card_oddDoublePoints_eq_two_mul_of_twoToOne hmaps hsurj hτmem hτne hπτ hfib hpar]
  push_cast
  ring

end OrderedInvolution

end SignedSelfIntersection

/-! ### 4. Lagrangian surgery $\mathbb{Z}/(2N)$-grading parity condition -/

section SurgeryGrading

/-- A transverse self-intersection point of degree `deg : ℤ` satisfies the
$\mathbb{Z}/(2N)$-grading compatibility condition for Lagrangian surgery when
$\mathrm{deg} \equiv 1 \pmod{2N}$. -/
def IsSurgeryGradableMod (N : ℕ) (deg : ℤ) : Prop :=
  deg ≡ 1 [ZMOD (2 * (N : ℤ))]

theorem isSurgeryGradableMod_def (N : ℕ) (deg : ℤ) :
    IsSurgeryGradableMod N deg ↔ deg ≡ 1 [ZMOD (2 * (N : ℤ))] := Iff.rfl

/-- Divisibility characterization: `IsSurgeryGradableMod N deg ↔ 2N ∣ (deg - 1)`. -/
theorem isSurgeryGradableMod_iff (N : ℕ) (deg : ℤ) :
    IsSurgeryGradableMod N deg ↔ (2 * (N : ℤ)) ∣ (deg - 1) := by
  rw [isSurgeryGradableMod_def, Int.modEq_iff_dvd]
  exact ⟨fun h ↦ by simpa [neg_sub] using h.neg_right,
    fun h ↦ by simpa [neg_sub] using h.neg_right⟩

/-- Degree $1$ satisfies the $\mathbb{Z}/(2N)$-grading condition for every $N \in \mathbb{N}$. -/
@[simp]
theorem isSurgeryGradableMod_one (N : ℕ) : IsSurgeryGradableMod N 1 :=
  Int.ModEq.refl 1

/-- For $N = 0$ (integral $\mathbb{Z}$-grading), surgery gradability is equivalent to
$\mathrm{deg} = 1$. -/
@[simp]
theorem isSurgeryGradableMod_zero_iff (deg : ℤ) : IsSurgeryGradableMod 0 deg ↔ deg = 1 := by
  simp [isSurgeryGradableMod_iff, sub_eq_zero]

/-- For $N = 1$ ($\mathbb{Z}/2$-grading), surgery gradability is equivalent to oddness. -/
theorem isSurgeryGradableMod_one_iff (deg : ℤ) : IsSurgeryGradableMod 1 deg ↔ Odd deg := by
  rw [isSurgeryGradableMod_iff]
  simp only [Nat.cast_one, mul_one]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩, fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩⟩

/-- Reduction of the modulus: if $M \mid N$, then $\mathbb{Z}/(2N)$-surgery gradability implies
$\mathbb{Z}/(2M)$-surgery gradability. -/
theorem isSurgeryGradableMod_of_dvd {M N : ℕ} {deg : ℤ} (hdvd : M ∣ N)
    (h : IsSurgeryGradableMod N deg) :
    IsSurgeryGradableMod M deg := by
  rw [isSurgeryGradableMod_iff] at h ⊢
  exact (mul_dvd_mul_left 2 (Int.natCast_dvd_natCast.2 hdvd)).trans h

/-- For every $N \in \mathbb{N}$, any $\mathbb{Z}/(2N)$-surgery-gradable degree is odd. -/
theorem odd_of_isSurgeryGradableMod {N : ℕ} {deg : ℤ} (h : IsSurgeryGradableMod N deg) :
    Odd deg := by
  obtain ⟨m, hm⟩ := (isSurgeryGradableMod_iff N deg).1 h
  exact ⟨(N : ℤ) * m, by linarith⟩

/-- No even degree satisfies the $\mathbb{Z}/(2N)$-surgery grading condition for any
$N \in \mathbb{N}$. -/
theorem not_isSurgeryGradableMod_of_even (N : ℕ) {deg : ℤ} (h : Even deg) :
    ¬ IsSurgeryGradableMod N deg :=
  fun hg ↦ (Int.not_odd_iff_even.2 h) (odd_of_isSurgeryGradableMod hg)

/-- A self-intersection point of degree $2$ fails the $\mathbb{Z}/(2N)$-surgery grading condition
for every $N \in \mathbb{N}$ (including $N = 2$, i.e., $\mathbb{Z}/4$-grading). -/
theorem not_isSurgeryGradableMod_two (N : ℕ) : ¬ IsSurgeryGradableMod N 2 :=
  not_isSurgeryGradableMod_of_even N even_two

end SurgeryGrading

/-! ### 5. Standard planar witnesses for Lagrangian self-intersections -/

section PlanarWitnesses

/-- The horizontal axis inclusion $q \mapsto (q, 0)$ into the standard symplectic plane
$(\mathbb{R}^2, dq \wedge dp)$. -/
def horizontalAxisImmersion : ℝ → ℝ × ℝ :=
  fun q ↦ (q, 0)

@[simp]
theorem horizontalAxisImmersion_apply (q : ℝ) : horizontalAxisImmersion q = (q, 0) := rfl

/-- The disjoint union of the two coordinate axes $\mathbb{R} \sqcup \mathbb{R} \to \mathbb{R}^2$,
a smooth Lagrangian immersion with a single transverse simple double point at the origin. -/
def transverseAxesImmersion : ℝ ⊕ ℝ → ℝ × ℝ :=
  Sum.elim horizontalAxisImmersion (fun p ↦ (0, p))

@[simp]
theorem transverseAxesImmersion_inl (q : ℝ) : transverseAxesImmersion (Sum.inl q) = (q, 0) := rfl

@[simp]
theorem transverseAxesImmersion_inr (p : ℝ) : transverseAxesImmersion (Sum.inr p) = (0, p) := rfl

private theorem mfderiv_horizontalAxis_apply (q v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) horizontalAxisImmersion q v = (v, 0) := by
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ) q v = (v, 0)
  rw [(ContinuousLinearMap.inl ℝ ℝ ℝ).mfderiv_eq]
  rfl

private theorem mfderiv_verticalAxis_apply (p v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ ↦ ((0 : ℝ), t)) p v = (0, v) := by
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.inr ℝ ℝ ℝ) p v = (0, v)
  rw [(ContinuousLinearMap.inr ℝ ℝ ℝ).mfderiv_eq]
  rfl

private theorem range_mfderiv_eq_top_prod_bot {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℝ M] {f : M → ℝ × ℝ} {x : M}
    (hx : ∀ v : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) f x v = (v, 0)) :
    ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) f x).range : Submodule ℝ (ℝ × ℝ)) =
      ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)) := by
  refine Submodule.ext fun ⟨a, b⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h1 : ((v, (0 : ℝ)) : ℝ × ℝ) = (a, b) := (hx v).symm.trans hv
    exact ⟨trivial, (Prod.mk.inj h1).2.symm⟩
  · rintro ⟨_, hb⟩
    exact ⟨a, (hx a).trans (Prod.ext rfl hb.symm)⟩

private theorem range_mfderiv_eq_bot_prod_top {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℝ M] {f : M → ℝ × ℝ} {x : M}
    (hx : ∀ v : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) f x v = (0, v)) :
    ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) f x).range : Submodule ℝ (ℝ × ℝ)) =
      ((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)) := by
  refine Submodule.ext fun ⟨a, b⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h1 : (((0 : ℝ), v) : ℝ × ℝ) = (a, b) := (hx v).symm.trans hv
    exact ⟨(Prod.mk.inj h1).1.symm, trivial⟩
  · rintro ⟨ha, _⟩
    exact ⟨b, (hx b).trans (Prod.ext ha.symm rfl)⟩

/-- The horizontal axis inclusion is a Lagrangian immersion in $(\mathbb{R}^2, dq \wedge dp)$. -/
theorem isLagrangianImmersion_horizontalAxisImmersion :
    (SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := ℝ))).IsLagrangianImmersion
      𝓘(ℝ, ℝ) horizontalAxisImmersion := by
  refine ⟨(ContinuousLinearMap.inl ℝ ℝ ℝ).contMDiff.isImmersion_of_injective_mfderiv (by simp)
    fun q a b h ↦ ?_,
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_forall.2 fun q ↦ ?_,
    by simp [Module.finrank_prod]⟩
  · have h' : (a, (0 : ℝ)) = (b, 0) :=
      (mfderiv_horizontalAxis_apply q a).symm.trans (h.trans (mfderiv_horizontalAxis_apply q b))
    exact (Prod.mk.inj h').1
  · rw [SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt]
    have hr := range_mfderiv_eq_top_prod_bot (mfderiv_horizontalAxis_apply q)
    exact hr.symm ▸ (SymplecticForm.isLagrangian_prod_top_bot (V := ℝ)).isIsotropic

/-- The horizontal axis immersion is injective and hence has empty self-intersection locus. -/
theorem selfIntersectionSet_horizontalAxisImmersion :
    selfIntersectionSet horizontalAxisImmersion = ∅ :=
  selfIntersectionSet_eq_empty_of_injective fun _ _ h ↦ congrArg Prod.fst h

/-- The disjoint union of the two coordinate axes is a Lagrangian immersion in
$(\mathbb{R}^2, dq \wedge dp)$. -/
theorem isLagrangianImmersion_transverseAxesImmersion :
    (SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := ℝ))).IsLagrangianImmersion
      𝓘(ℝ, ℝ) transverseAxesImmersion := by
  have hf₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ horizontalAxisImmersion :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).contMDiff
  have hf₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ ↦ ((0 : ℝ), p)) :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).contMDiff
  refine ⟨(ContMDiff.sumElim hf₁ hf₂).isImmersion_of_injective_mfderiv (by simp) fun x a b h ↦ ?_,
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_forall.2 fun x ↦ ?_,
    by simp [Module.finrank_prod]⟩
  · cases x with
    | inl q =>
      have ha : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) transverseAxesImmersion (Sum.inl q) a = (a, 0) := by
        rw [transverseAxesImmersion, mfderiv_sumElim_inl]
        exact mfderiv_horizontalAxis_apply q a
      have hb : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) transverseAxesImmersion (Sum.inl q) b = (b, 0) := by
        rw [transverseAxesImmersion, mfderiv_sumElim_inl]
        exact mfderiv_horizontalAxis_apply q b
      exact (Prod.mk.inj (ha.symm.trans (h.trans hb))).1
    | inr p =>
      have ha : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) transverseAxesImmersion (Sum.inr p) a = (0, a) := by
        rw [transverseAxesImmersion, mfderiv_sumElim_inr]
        exact mfderiv_verticalAxis_apply p a
      have hb : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) transverseAxesImmersion (Sum.inr p) b = (0, b) := by
        rw [transverseAxesImmersion, mfderiv_sumElim_inr]
        exact mfderiv_verticalAxis_apply p b
      exact (Prod.mk.inj (ha.symm.trans (h.trans hb))).2
  · rw [SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt]
    cases x with
    | inl q =>
      have hr := range_mfderiv_eq_top_prod_bot (f := transverseAxesImmersion) (x := Sum.inl q)
        fun v ↦ by
          rw [transverseAxesImmersion, mfderiv_sumElim_inl]
          exact mfderiv_horizontalAxis_apply q v
      exact hr.symm ▸ (SymplecticForm.isLagrangian_prod_top_bot (V := ℝ)).isIsotropic
    | inr p =>
      have hr := range_mfderiv_eq_bot_prod_top (f := transverseAxesImmersion) (x := Sum.inr p)
        fun v ↦ by
          rw [transverseAxesImmersion, mfderiv_sumElim_inr]
          exact mfderiv_verticalAxis_apply p v
      exact hr.symm ▸ (SymplecticForm.isLagrangian_prod_bot_top (V := ℝ)).isIsotropic

/-- The ordered self-intersection locus of `transverseAxesImmersion` is
`{Sum.inl 0, Sum.inr 0}`. -/
theorem selfIntersectionSet_transverseAxesImmersion :
    selfIntersectionSet transverseAxesImmersion = {Sum.inl 0, Sum.inr 0} := by
  ext x
  simp only [mem_selfIntersectionSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, hyx, hxy⟩ ↦ ?_, fun hx ↦ hx.elim (fun h ↦ h ▸ ⟨Sum.inr 0, by simp, rfl⟩)
    (fun h ↦ h ▸ ⟨Sum.inl 0, by simp, rfl⟩)⟩
  cases x with
  | inl q =>
    cases y with
    | inl q' =>
      simp only [transverseAxesImmersion_inl, Prod.mk.injEq] at hxy
      exact absurd (congrArg Sum.inl hxy.1.symm) hyx
    | inr p =>
      simp only [transverseAxesImmersion_inl, transverseAxesImmersion_inr, Prod.mk.injEq] at hxy
      exact Or.inl (congrArg Sum.inl hxy.1)
  | inr p =>
    cases y with
    | inl q =>
      simp only [transverseAxesImmersion_inr, transverseAxesImmersion_inl, Prod.mk.injEq] at hxy
      exact Or.inr (congrArg Sum.inr hxy.2)
    | inr p' =>
      simp only [transverseAxesImmersion_inr, Prod.mk.injEq] at hxy
      exact absurd (congrArg Sum.inr hxy.2.symm) hyx

/-- `transverseAxesImmersion` has simple double points. -/
theorem hasSimpleDoublePoints_transverseAxesImmersion :
    HasSimpleDoublePoints transverseAxesImmersion := by
  intro x y z hxy hxz
  cases x with
  | inl q =>
    cases y with
    | inl q' =>
      simp only [transverseAxesImmersion_inl, Prod.mk.injEq] at hxy
      exact Or.inl (congrArg Sum.inl hxy.1)
    | inr p =>
      cases z with
      | inl q'' =>
        simp only [transverseAxesImmersion_inl, Prod.mk.injEq] at hxz
        exact Or.inr (Or.inl (congrArg Sum.inl hxz.1))
      | inr p' =>
        simp only [transverseAxesImmersion_inl, transverseAxesImmersion_inr,
          Prod.mk.injEq] at hxy hxz
        exact Or.inr (Or.inr (congrArg Sum.inr (hxy.2.symm.trans hxz.2)))
  | inr p =>
    cases y with
    | inr p' =>
      simp only [transverseAxesImmersion_inr, Prod.mk.injEq] at hxy
      exact Or.inl (congrArg Sum.inr hxy.2)
    | inl q =>
      cases z with
      | inr p'' =>
        simp only [transverseAxesImmersion_inr, Prod.mk.injEq] at hxz
        exact Or.inr (Or.inl (congrArg Sum.inr hxz.2))
      | inl q' =>
        simp only [transverseAxesImmersion_inr, transverseAxesImmersion_inl,
          Prod.mk.injEq] at hxy hxz
        exact Or.inr (Or.inr (congrArg Sum.inl (hxy.1.symm.trans hxz.1)))

/-- `transverseAxesImmersion` has transverse self-intersections. -/
theorem hasTransverseSelfIntersections_transverseAxesImmersion :
    HasTransverseSelfIntersections 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) transverseAxesImmersion := by
  have hsup : ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)) ⊔
      ((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)) = ⊤ := by
    ext ⟨a, b⟩
    simp only [Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_top, true_and,
      Submodule.mem_bot, and_true, iff_true]
    exact ⟨(a, 0), rfl, (0, b), rfl, by ext <;> simp⟩
  intro x y hxy hfeq
  cases x with
  | inl q =>
    cases y with
    | inl q' =>
      simp only [transverseAxesImmersion_inl, Prod.mk.injEq] at hfeq
      exact absurd (congrArg Sum.inl hfeq.1) hxy
    | inr p =>
      have h1 := range_mfderiv_eq_top_prod_bot (f := transverseAxesImmersion) (x := Sum.inl q)
        fun v ↦ by
          rw [transverseAxesImmersion, mfderiv_sumElim_inl]
          exact mfderiv_horizontalAxis_apply q v
      have h2 := range_mfderiv_eq_bot_prod_top (f := transverseAxesImmersion) (x := Sum.inr p)
        fun v ↦ by
          rw [transverseAxesImmersion, mfderiv_sumElim_inr]
          exact mfderiv_verticalAxis_apply p v
      exact (congrArg₂ (· ⊔ ·) h1 h2).trans hsup
  | inr p =>
    cases y with
    | inl q =>
      have h1 := range_mfderiv_eq_bot_prod_top (f := transverseAxesImmersion) (x := Sum.inr p)
        fun v ↦ by
          rw [transverseAxesImmersion, mfderiv_sumElim_inr]
          exact mfderiv_verticalAxis_apply p v
      have h2 := range_mfderiv_eq_top_prod_bot (f := transverseAxesImmersion) (x := Sum.inl q)
        fun v ↦ by
          rw [transverseAxesImmersion, mfderiv_sumElim_inl]
          exact mfderiv_horizontalAxis_apply q v
      have hsup' : ((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)) ⊔
          ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)) = ⊤ := by
        rw [sup_comm]; exact hsup
      exact (congrArg₂ (· ⊔ ·) h1 h2).trans hsup'
    | inr p' =>
      simp only [transverseAxesImmersion_inr, Prod.mk.injEq] at hfeq
      exact absurd (congrArg Sum.inr hfeq.2) hxy

/-- The geometric self-intersection image of `transverseAxesImmersion` is `{(0, 0)}`. -/
theorem image_selfIntersectionSet_transverseAxesImmersion :
    transverseAxesImmersion '' selfIntersectionSet transverseAxesImmersion = {(0, 0)} := by
  rw [selfIntersectionSet_transverseAxesImmersion, Set.image_pair]
  simp

/-- The ordered self-intersection locus of `transverseAxesImmersion` has cardinality $2$. -/
theorem card_selfIntersectionSet_transverseAxesImmersion :
    Nat.card (selfIntersectionSet transverseAxesImmersion) = 2 := by
  rw [selfIntersectionSet_transverseAxesImmersion, Nat.card_coe_set_eq]
  exact Set.ncard_pair (by simp : (Sum.inl (0 : ℝ) : ℝ ⊕ ℝ) ≠ Sum.inr 0)

/-- The geometric self-intersection image of `transverseAxesImmersion` has cardinality $1$. -/
theorem card_image_selfIntersectionSet_transverseAxesImmersion :
    Nat.card (transverseAxesImmersion '' selfIntersectionSet transverseAxesImmersion) = 1 := by
  rw [image_selfIntersectionSet_transverseAxesImmersion, Nat.card_coe_set_eq]
  exact Set.ncard_singleton ((0, 0) : ℝ × ℝ)

/-- Non-tautology witness for `HasTransverseSelfIntersections`: doubling the horizontal axis
produces a non-transverse self-intersection along $\mathbb{R} \times \{0\}$. -/
theorem not_hasTransverseSelfIntersections_doubleHorizontalAxis :
    ¬ HasTransverseSelfIntersections 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (Sum.elim horizontalAxisImmersion horizontalAxisImmersion) := by
  intro h
  have h1 := range_mfderiv_eq_top_prod_bot
    (f := Sum.elim horizontalAxisImmersion horizontalAxisImmersion) (x := Sum.inl 0)
    fun v ↦ by
      rw [mfderiv_sumElim_inl]
      exact mfderiv_horizontalAxis_apply 0 v
  have h2 := range_mfderiv_eq_top_prod_bot
    (f := Sum.elim horizontalAxisImmersion horizontalAxisImmersion) (x := Sum.inr 0)
    fun v ↦ by
      rw [mfderiv_sumElim_inr]
      exact mfderiv_horizontalAxis_apply 0 v
  have htop : ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)) = ⊤ := by
    have hsup : ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)) ⊔
        ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)) = ⊤ :=
      (congrArg₂ (· ⊔ ·) h1 h2).symm.trans (h (Sum.inl 0) (Sum.inr 0) (by simp) rfl)
    rwa [sup_idem] at hsup
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)) := by
    rw [htop]; trivial
  simp [Submodule.mem_prod, Submodule.mem_bot] at hmem

/-- Non-tautology witness for `HasSimpleDoublePoints`: three lines meeting at the origin fail
`HasSimpleDoublePoints`. -/
theorem not_hasSimpleDoublePoints_tripleAxes :
    ¬ HasSimpleDoublePoints (Sum.elim horizontalAxisImmersion
      (Sum.elim (fun p : ℝ ↦ ((0 : ℝ), p)) (fun t : ℝ ↦ (t, t)))) := by
  intro h
  rcases h (Sum.inl 0) (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) rfl rfl with h' | h' | h' <;>
    simp at h'

end PlanarWitnesses

end TauCeti
