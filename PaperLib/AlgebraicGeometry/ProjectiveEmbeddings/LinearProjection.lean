module

public import PaperLib.LinearAlgebra.Projectivization.Subspace

/-!
# Projective Joins, Higher Secant Loci, and Linear Projections

This module develops projective join membership criteria, higher secant loci over division rings,
and the fiber structure and secant avoidance criterion for linear projections of projective spaces,
together with concrete positive and negative separation witnesses over `ℚ`.

The projective join `Projectivization.joinLine`, `Projectivization.Subspace.submodule_span`, and
surjectivity of linear projections
(`Projectivization.image_linearProjection_linearProjectionDomain_of_surjective`) are re-exported
from `PaperLib.LinearAlgebra.Projectivization.Subspace`. Field-polymorphic projective zero loci
`Projectivization.zeroLocus` live in `PaperLib.LinearAlgebra.Projectivization.ZeroLocus`.

## Main declarations

- `Projectivization.Subspace.span_eq_projectivization_iSup`,
  `Projectivization.joinLine_eq_projectivization_sup`, `Projectivization.mem_joinLine_iff`,
  `Projectivization.mk_mem_joinLine_iff`, `Projectivization.mem_joinLine_iff_exists_smul_add`,
  `Projectivization.coe_span_singleton`, `Projectivization.coe_joinLine_self`,
  `Projectivization.secantSet`, `Projectivization.secantLocus`,
  `Projectivization.secantLocus_two`: projective spans, join membership API, secant sets, and
  higher `k`-secant loci over division rings.
- `Projectivization.mem_linearProjectionDomain_iff_disjoint`,
  `Projectivization.submodule_linearProjection`, `Projectivization.linearProjection_eq_iff`,
  `Projectivization.linearProjection_eq_iff_exists_units_sub_mem_ker`,
  `Projectivization.linearProjection_eq_iff_not_disjoint_joinLine`,
  `Projectivization.injOn_linearProjection_iff_disjoint_secantSet`: fiber characterizations and
  the secant avoidance criterion for `Projectivization.linearProjection`.
- `Projectivization.exists_nontrivial_injOn_linearProjection_rat`,
  `Projectivization.exists_nontrivial_not_injOn_linearProjection_rat`: concrete non-vacuity and
  separation witnesses over `ℚ`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Part 1: Projective joins and higher secant loci over division rings -/

section SubspaceAndJoin

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The projective span `Subspace.span S` equals the projectivization of
`⨆ p ∈ S, p.submodule`. -/
theorem Subspace.span_eq_projectivization_iSup (S : Set (ℙ K V)) :
    Subspace.span S = (⨆ p ∈ S, p.submodule).projectivization := by
  rw [← Subspace.submodule_span, Submodule.projectivization, OrderIso.symm_apply_apply]

/-- The projective join of `p` and `q` is the projectivization of `p.submodule ⊔ q.submodule`. -/
theorem joinLine_eq_projectivization_sup (p q : ℙ K V) :
    joinLine p q = (p.submodule ⊔ q.submodule).projectivization := by
  rw [← submodule_joinLine, Submodule.projectivization, OrderIso.symm_apply_apply]

/-- A projective point `r` lies on `joinLine p q` if and only if
`r.submodule ≤ p.submodule ⊔ q.submodule`. -/
@[simp, grind =]
theorem mem_joinLine_iff {p q r : ℙ K V} :
    r ∈ joinLine p q ↔ r.submodule ≤ p.submodule ⊔ q.submodule := by
  rw [joinLine_eq_projectivization_sup, Submodule.mem_projectivization_iff_submodule_le]

/-- For a nonzero vector `v : V`, `[v]` lies on `joinLine p q` iff
`v ∈ p.submodule ⊔ q.submodule`. -/
theorem mk_mem_joinLine_iff {p q : ℙ K V} {v : V} (hv : v ≠ 0) :
    mk K v hv ∈ joinLine p q ↔ v ∈ p.submodule ⊔ q.submodule := by
  rw [mem_joinLine_iff, submodule_mk, Submodule.span_singleton_le_iff_mem]

/-- A point `r` lies on `joinLine p q` if and only if `r.rep` is a `K`-linear combination of
`p.rep` and `q.rep`. -/
theorem mem_joinLine_iff_exists_smul_add {p q r : ℙ K V} :
    r ∈ joinLine p q ↔ ∃ a b : K, a • p.rep + b • q.rep = r.rep := by
  conv_lhs => rw [← r.mk_rep]
  rw [mk_mem_joinLine_iff, p.submodule_eq, q.submodule_eq, Submodule.mem_sup]
  simp only [Submodule.mem_span_singleton, exists_exists_eq_and]

/-- The projective span of a singleton `{p}` has underlying set `{p}`. -/
@[simp]
theorem coe_span_singleton (p : ℙ K V) : (Subspace.span {p} : Set (ℙ K V)) = {p} := by
  ext r
  rw [SetLike.mem_coe, Subspace.span_eq_projectivization_iSup, iSup_singleton,
    Submodule.mem_projectivization_iff_submodule_le, Set.mem_singleton_iff]
  refine ⟨fun h ↦ submodule_injective ?_, fun h ↦ h ▸ le_rfl⟩
  exact Submodule.eq_of_le_of_finrank_eq h
    ((finrank_submodule r).trans (finrank_submodule p).symm)

/-- The projective join of a point `p` with itself has underlying set `{p}`. -/
theorem coe_joinLine_self (p : ℙ K V) : (joinLine p p : Set (ℙ K V)) = {p} := by
  rw [joinLine_self, coe_span_singleton]

/-- The set-theoretic secant set of `X ⊆ ℙ K V`: the union of the projective joins
`joinLine p q` over all pairs `p, q ∈ X` (including diagonal pairs `p = q`). -/
def secantSet (X : Set (ℙ K V)) : Set (ℙ K V) :=
  ⋃ p ∈ X, ⋃ q ∈ X, (joinLine p q : Set (ℙ K V))

/-- Unfolding equation for `Projectivization.secantSet`. -/
theorem secantSet_def (X : Set (ℙ K V)) :
    secantSet X = ⋃ p ∈ X, ⋃ q ∈ X, (joinLine p q : Set (ℙ K V)) := by
  rfl

/-- A point `r` belongs to `secantSet X` if and only if `r ∈ joinLine p q` for some
`p, q ∈ X`. -/
@[grind =]
theorem mem_secantSet_iff {X : Set (ℙ K V)} {r : ℙ K V} :
    r ∈ secantSet X ↔ ∃ p ∈ X, ∃ q ∈ X, r ∈ joinLine p q := by
  simp only [secantSet_def, Set.mem_iUnion, SetLike.mem_coe, exists_prop]

/-- The set-theoretic `k`-secant locus of `X ⊆ ℙ K V`: the union of the projective spans
`Subspace.span S` over all finite subsets `S ⊆ X` with `S.card ≤ k`. -/
def secantLocus (k : ℕ) (X : Set (ℙ K V)) : Set (ℙ K V) :=
  ⋃ (S : Finset (ℙ K V)) (_ : (S : Set (ℙ K V)) ⊆ X) (_ : S.card ≤ k),
    (Subspace.span (S : Set (ℙ K V)) : Set (ℙ K V))

/-- Unfolding equation for `Projectivization.secantLocus`. -/
theorem secantLocus_def (k : ℕ) (X : Set (ℙ K V)) :
    secantLocus k X =
      ⋃ (S : Finset (ℙ K V)) (_ : (S : Set (ℙ K V)) ⊆ X) (_ : S.card ≤ k),
        (Subspace.span (S : Set (ℙ K V)) : Set (ℙ K V)) := by
  rfl

private theorem notMem_subspace_bot (r : ℙ K V) : r ∉ (⊥ : Subspace K V) := by
  rw [← SetLike.mem_coe, Subspace.bot_coe]
  exact Set.notMem_empty r

/-- A point `r` belongs to `secantLocus k X` if and only if `r` lies in the projective span of a
finite subset `S ⊆ X` of cardinality at most `k`. -/
@[grind =]
theorem mem_secantLocus_iff {k : ℕ} {X : Set (ℙ K V)} {r : ℙ K V} :
    r ∈ secantLocus k X ↔
      ∃ S : Finset (ℙ K V), (S : Set (ℙ K V)) ⊆ X ∧ S.card ≤ k ∧
        r ∈ Subspace.span (S : Set (ℙ K V)) := by
  simp only [secantLocus_def, Set.mem_iUnion, SetLike.mem_coe, exists_prop]

/-- Every subset `X ⊆ ℙ K V` is contained in its secant set `secantSet X`. -/
theorem subset_secantSet (X : Set (ℙ K V)) : X ⊆ secantSet X :=
  fun p hp ↦ mem_secantSet_iff.mpr ⟨p, hp, p, hp, mem_joinLine_left p p⟩

/-- `Projectivization.secantSet` is monotone with respect to set inclusion. -/
theorem secantSet_mono {X Y : Set (ℙ K V)} (hXY : X ⊆ Y) : secantSet X ⊆ secantSet Y := by
  intro r hr
  obtain ⟨p, hp, q, hq, hrpq⟩ := mem_secantSet_iff.mp hr
  exact mem_secantSet_iff.mpr ⟨p, hXY hp, q, hXY hq, hrpq⟩

/-- The `0`-secant locus of any subset `X` is empty. -/
@[simp]
theorem secantLocus_zero (X : Set (ℙ K V)) : secantLocus 0 X = ∅ := by
  ext r
  simp only [mem_secantLocus_iff, Nat.le_zero, Finset.card_eq_zero, Set.mem_empty_iff_false,
    iff_false, not_exists, not_and]
  rintro S - rfl
  simp [notMem_subspace_bot]

/-- The `1`-secant locus of any subset `X` is `X` itself. -/
@[simp]
theorem secantLocus_one (X : Set (ℙ K V)) : secantLocus 1 X = X := by
  ext r
  simp only [mem_secantLocus_iff]
  constructor
  · rintro ⟨S, hSX, hcard, hr⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hr
      simp [notMem_subspace_bot] at hr
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      have hpX : p ∈ X := hSX (by simp)
      have hrp : r ∈ (joinLine p p : Set (ℙ K V)) := by
        rw [SetLike.mem_coe, joinLine_self]
        simpa only [Finset.coe_singleton] using hr
      rw [coe_joinLine_self, Set.mem_singleton_iff] at hrp
      exact hrp ▸ hpX
  · intro hrX
    refine ⟨{r}, by simpa using hrX, by simp, ?_⟩
    exact Subspace.subset_span _ (by simp)

/-- Unconditionally for every subset `X ⊆ ℙ K V` (including `X = ∅`), the `2`-secant locus
`secantLocus 2 X` coincides with `secantSet X`. -/
theorem secantLocus_two (X : Set (ℙ K V)) : secantLocus 2 X = secantSet X := by
  classical
  ext r
  simp only [mem_secantLocus_iff, mem_secantSet_iff]
  constructor
  · rintro ⟨S, hSX, hcard, hr⟩
    have hlt : S.card < 3 := Nat.lt_succ_of_le hcard
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt2 | h2
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt2 with hlt1 | h1
      · have h0 : S.card = 0 := Nat.lt_one_iff.mp hlt1
        rw [Finset.card_eq_zero.mp h0] at hr
        simp [notMem_subspace_bot] at hr
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
        refine ⟨p, hSX (by simp), p, hSX (by simp), ?_⟩
        rw [joinLine_self]
        simpa only [Finset.coe_singleton] using hr
    · obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.mp h2
      refine ⟨p, hSX (by simp), q, hSX (by simp), ?_⟩
      rw [joinLine_def]
      simpa only [Finset.coe_pair] using hr
  · rintro ⟨p, hp, q, hq, hr⟩
    refine ⟨{p, q}, ?_, Finset.card_insert_le p {q}, ?_⟩
    · simp [Set.insert_subset_iff, hp, hq]
    · rw [joinLine_def] at hr
      simpa only [Finset.coe_pair] using hr

/-- The secant set of the empty subset is empty. -/
@[simp]
theorem secantSet_empty : secantSet (∅ : Set (ℙ K V)) = ∅ := by
  ext r
  simp [mem_secantSet_iff]

/-- For every `k : ℕ`, the `k`-secant locus of the empty subset is empty. -/
@[simp]
theorem secantLocus_empty (k : ℕ) : secantLocus k (∅ : Set (ℙ K V)) = ∅ := by
  ext r
  simp only [mem_secantLocus_iff, Set.subset_empty_iff, Finset.coe_eq_empty,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  rintro S rfl _
  simp [notMem_subspace_bot]

/-- `Projectivization.secantLocus` is monotone in the secant order `k`. -/
theorem secantLocus_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : Set (ℙ K V)) :
    secantLocus k₁ X ⊆ secantLocus k₂ X := by
  intro r hr
  obtain ⟨S, hSX, hcard, hrS⟩ := mem_secantLocus_iff.mp hr
  exact mem_secantLocus_iff.mpr ⟨S, hSX, hcard.trans hk, hrS⟩

/-- `Projectivization.secantLocus` is monotone with respect to subset inclusion. -/
theorem secantLocus_mono_right (k : ℕ) {X Y : Set (ℙ K V)} (hXY : X ⊆ Y) :
    secantLocus k X ⊆ secantLocus k Y := by
  intro r hr
  obtain ⟨S, hSX, hcard, hrS⟩ := mem_secantLocus_iff.mp hr
  exact mem_secantLocus_iff.mpr ⟨S, hSX.trans hXY, hcard, hrS⟩

/-- Submodule characterization of membership in the `k`-secant locus `secantLocus k X`. -/
theorem mem_secantLocus_iff_submodule_le {k : ℕ} {X : Set (ℙ K V)} {r : ℙ K V} :
    r ∈ secantLocus k X ↔
      ∃ S : Finset (ℙ K V), (S : Set (ℙ K V)) ⊆ X ∧ S.card ≤ k ∧
        r.submodule ≤ ⨆ p ∈ S, p.submodule := by
  simp only [mem_secantLocus_iff, Subspace.span_eq_projectivization_iSup,
    Submodule.mem_projectivization_iff_submodule_le, Finset.mem_coe]

end SubspaceAndJoin

/-! ### Part 2: Fiber structure and secant avoidance for linear projections -/

section LinearProjection

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A projective point `p ∈ ℙ K V` lies in `linearProjectionDomain G` if and only if its
underlying line `p.submodule` is disjoint from `LinearMap.ker G`. -/
theorem mem_linearProjectionDomain_iff_disjoint {G : V →ₗ[K] W} {p : ℙ K V} :
    p ∈ linearProjectionDomain G ↔ Disjoint p.submodule (LinearMap.ker G) := by
  rw [mem_linearProjectionDomain_iff, p.submodule_eq, Submodule.disjoint_def]
  constructor
  · intro hG v hv hvker
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [LinearMap.mem_ker, map_smul, smul_eq_zero] at hvker
    rcases hvker with rfl | h0
    · exact zero_smul K p.rep
    · exact (hG h0).elim
  · intro hdisj hGrep
    exact p.rep_ne_zero
      (hdisj p.rep (Submodule.mem_span_singleton_self p.rep) (LinearMap.mem_ker.mpr hGrep))

variable [Nonempty (ℙ K W)]

/-- For any point `p ∈ linearProjectionDomain G`, the underlying line of `linearProjection G p` is
the linear image `p.submodule.map G`. -/
theorem submodule_linearProjection {G : V →ₗ[K] W} {p : ℙ K V}
    (hp : p ∈ linearProjectionDomain G) :
    (linearProjection G p).submodule = p.submodule.map G := by
  have hG : G p.rep ≠ 0 := (mem_linearProjectionDomain_iff G).mp hp
  conv_lhs => rw [← p.mk_rep]
  rw [linearProjection_mk G p.rep_ne_zero hG, submodule_mk, p.submodule_eq, Submodule.map_span,
    Set.image_singleton]

/-- Two points `p, q ∈ linearProjectionDomain G` have the same image under `linearProjection G`
if and only if `p.submodule ≤ q.submodule ⊔ LinearMap.ker G` (i.e., `p` lies in the projective
span of `q` and the center of projection). -/
theorem linearProjection_eq_iff {G : V →ₗ[K] W} {p q : ℙ K V}
    (hp : p ∈ linearProjectionDomain G) (hq : q ∈ linearProjectionDomain G) :
    linearProjection G p = linearProjection G q ↔
      p.submodule ≤ q.submodule ⊔ LinearMap.ker G := by
  have hGp : G p.rep ≠ 0 := (mem_linearProjectionDomain_iff G).mp hp
  have hGq : G q.rep ≠ 0 := (mem_linearProjectionDomain_iff G).mp hq
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep]
  rw [linearProjection_mk G p.rep_ne_zero hGp, linearProjection_mk G q.rep_ne_zero hGq,
    mk_eq_mk_iff', p.submodule_eq, q.submodule_eq, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a • q.rep, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, p.rep - a • q.rep, ?_,
      add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, ha, sub_self]
  · rintro ⟨y, hy, z, hz, hyz⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨a, ?_⟩
    have hmap := congrArg G hyz
    rw [map_add, map_smul, LinearMap.mem_ker.mp hz, add_zero] at hmap
    exact hmap

/-- Two points `p, q ∈ linearProjectionDomain G` have the same image under `linearProjection G`
if and only if `p.rep - (u : K) • q.rep ∈ LinearMap.ker G` for some unit scalar `u : Kˣ`. -/
theorem linearProjection_eq_iff_exists_units_sub_mem_ker {G : V →ₗ[K] W} {p q : ℙ K V}
    (hp : p ∈ linearProjectionDomain G) (hq : q ∈ linearProjectionDomain G) :
    linearProjection G p = linearProjection G q ↔
      ∃ u : Kˣ, p.rep - (u : K) • q.rep ∈ LinearMap.ker G := by
  have hGp : G p.rep ≠ 0 := (mem_linearProjectionDomain_iff G).mp hp
  have hGq : G q.rep ≠ 0 := (mem_linearProjectionDomain_iff G).mp hq
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep]
  rw [linearProjection_mk G p.rep_ne_zero hGp, linearProjection_mk G q.rep_ne_zero hGq,
    mk_eq_mk_iff]
  refine exists_congr fun u ↦ ?_
  rw [LinearMap.mem_ker, map_sub, map_smul, Units.smul_def, sub_eq_zero, eq_comm]

/-- Distinct points `p ≠ q` in `linearProjectionDomain G` have the same image under
`linearProjection G` if and only if their projective join `joinLine p q` meets the center
`(LinearMap.ker G).projectivization`. -/
theorem linearProjection_eq_iff_not_disjoint_joinLine {G : V →ₗ[K] W} {p q : ℙ K V}
    (hp : p ∈ linearProjectionDomain G) (hq : q ∈ linearProjectionDomain G) (hpq : p ≠ q) :
    linearProjection G p = linearProjection G q ↔
      ¬ Disjoint (joinLine p q : Set (ℙ K V))
        ((LinearMap.ker G).projectivization : Set (ℙ K V)) := by
  rw [Set.not_disjoint_iff]
  constructor
  · intro heq
    obtain ⟨u, hu⟩ := (linearProjection_eq_iff_exists_units_sub_mem_ker hp hq).mp heq
    have hv_ne : p.rep - (u : K) • q.rep ≠ 0 := by
      intro hzero
      apply hpq
      rw [← p.mk_rep, ← q.mk_rep, mk_eq_mk_iff]
      exact ⟨u, by simpa [Units.smul_def] using (sub_eq_zero.mp hzero).symm⟩
    refine ⟨mk K (p.rep - (u : K) • q.rep) hv_ne, ?_, ?_⟩
    · rw [SetLike.mem_coe, mk_mem_joinLine_iff, p.submodule_eq, q.submodule_eq, sub_eq_add_neg]
      refine Submodule.add_mem_sup (Submodule.mem_span_singleton_self p.rep) ?_
      exact Submodule.mem_span_singleton.mpr ⟨-(u : K), by simp⟩
    · rwa [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
  · rintro ⟨r, hrjoin, hrker⟩
    rw [SetLike.mem_coe, mem_joinLine_iff_exists_smul_add] at hrjoin
    obtain ⟨a, b, hab⟩ := hrjoin
    have hrG : G r.rep = 0 := by
      have hle : r.submodule ≤ LinearMap.ker G :=
        (Submodule.mem_projectivization_iff_submodule_le _ _).mp hrker
      have hmem : r.rep ∈ r.submodule := by
        rw [r.submodule_eq]
        exact Submodule.mem_span_singleton_self r.rep
      exact LinearMap.mem_ker.mp (hle hmem)
    have ha_ne : a ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_add] at hab
      have hb_ne : b ≠ 0 := by
        rintro rfl
        exact r.rep_ne_zero (by simpa using hab.symm)
      have hGq : G q.rep = 0 := by
        have hmap := congrArg G hab
        rw [map_smul, hrG, smul_eq_zero] at hmap
        exact hmap.resolve_left hb_ne
      exact (mem_linearProjectionDomain_iff G).mp hq hGq
    rw [linearProjection_eq_iff hp hq, p.submodule_eq, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_sup]
    refine ⟨(-a⁻¹ * b) • q.rep, ?_, a⁻¹ • r.rep, ?_, ?_⟩
    · rw [q.submodule_eq]
      exact Submodule.mem_span_singleton.mpr ⟨-a⁻¹ * b, rfl⟩
    · rw [LinearMap.mem_ker, map_smul, hrG, smul_zero]
    · have hmul : a⁻¹ • (a • p.rep + b • q.rep) = a⁻¹ • r.rep :=
        congrArg (a⁻¹ • ·) hab
      rw [smul_add, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, smul_smul] at hmul
      rw [neg_mul, neg_smul, neg_add_eq_iff_eq_add, add_comm]
      exact hmul.symm

/-- **Secant Avoidance Criterion**: for any subset `X ⊆ linearProjectionDomain G`, the linear
projection `linearProjection G` is injective on `X` if and only if the secant set `secantSet X` is
disjoint from the projectivized kernel `(LinearMap.ker G).projectivization`. -/
theorem injOn_linearProjection_iff_disjoint_secantSet {G : V →ₗ[K] W} {X : Set (ℙ K V)}
    (hX : X ⊆ linearProjectionDomain G) :
    Set.InjOn (linearProjection G) X ↔
      Disjoint (secantSet X) ((LinearMap.ker G).projectivization : Set (ℙ K V)) := by
  rw [Set.disjoint_left]
  constructor
  · intro hinj r hrsec hrker
    obtain ⟨p, hpX, q, hqX, hrpq⟩ := mem_secantSet_iff.mp hrsec
    by_cases hpq : p = q
    · subst hpq
      have hrp : r = p := by
        simpa using (show r ∈ (joinLine p p : Set (ℙ K V)) from hrpq)
      subst hrp
      have hle : r.submodule ≤ LinearMap.ker G :=
        (Submodule.mem_projectivization_iff_submodule_le _ _).mp hrker
      have hmem : r.rep ∈ r.submodule := by
        rw [r.submodule_eq]
        exact Submodule.mem_span_singleton_self r.rep
      exact (mem_linearProjectionDomain_iff G).mp (hX hpX) (LinearMap.mem_ker.mp (hle hmem))
    · have heq : linearProjection G p = linearProjection G q :=
        (linearProjection_eq_iff_not_disjoint_joinLine (hX hpX) (hX hqX) hpq).mpr
          (Set.not_disjoint_iff.mpr ⟨r, hrpq, hrker⟩)
      exact hpq (hinj hpX hqX heq)
  · intro hdisj p hpX q hqX heq
    by_contra hpq
    have hndisj :
        ¬ Disjoint (joinLine p q : Set (ℙ K V))
          ((LinearMap.ker G).projectivization : Set (ℙ K V)) :=
      (linearProjection_eq_iff_not_disjoint_joinLine (hX hpX) (hX hqX) hpq).mp heq
    obtain ⟨r, hrpq, hrker⟩ := Set.not_disjoint_iff.mp hndisj
    exact hdisj (mem_secantSet_iff.mpr ⟨p, hpX, q, hqX, hrpq⟩) hrker

end LinearProjection

/-! ### Part 3: Concrete non-vacuity and separation witnesses over `ℚ` -/

section RationalWitnesses

/-- Coordinate linear projection `(Fin 3 → K) →ₗ[K] (Fin 2 → K)` forgetting the last
coordinate (`![x, y, z] ↦ ![x, y]`), with center `[0 : 0 : 1]`. -/
private def coordProjFinThree (K : Type*) [Semiring K] : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.funLeft K K Fin.castSucc

private lemma coordProjFinThree_apply {K : Type*} [Semiring K] (v : Fin 3 → K) (i : Fin 2) :
    coordProjFinThree K v i = v i.castSucc :=
  rfl

/-- Concrete positive witness in `ℙ ℚ (Fin 3 → ℚ)` for coordinate projection
`[x : y : z] ↦ [x : y]` from center `[0 : 0 : 1]`: a `2`-point subset
`X ⊆ linearProjectionDomain G` on which `linearProjection G` is injective and whose secant line
misses the center. -/
theorem exists_nontrivial_injOn_linearProjection_rat :
    ∃ (G : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) (X : Set (ℙ ℚ (Fin 3 → ℚ))),
      (∀ v, G v = ![v 0, v 1]) ∧
      (∃ p₁ ∈ X, ∃ p₂ ∈ X, p₁ ≠ p₂) ∧
      X ⊆ linearProjectionDomain G ∧
      Set.InjOn (linearProjection G) X ∧
      Disjoint (secantSet X)
        ((LinearMap.ker G).projectivization : Set (ℙ ℚ (Fin 3 → ℚ))) := by
  let G := coordProjFinThree ℚ
  have hG_eq : ∀ v : Fin 3 → ℚ, G v = ![v 0, v 1] := fun v ↦ by
    ext i
    fin_cases i <;> rfl
  have hv₁ : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hv₂ : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  let p₁ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, 0, 0] hv₁
  let p₂ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![0, 1, 0] hv₂
  have hGp₁ : G ![1, 0, 0] ≠ 0 := fun h ↦ by
    simpa [G, coordProjFinThree_apply] using congrFun h 0
  have hGp₂ : G ![0, 1, 0] ≠ 0 := fun h ↦ by
    simpa [G, coordProjFinThree_apply] using congrFun h 1
  have hp₁_dom : p₁ ∈ linearProjectionDomain G :=
    (mk_mem_linearProjectionDomain_iff G hv₁).mpr hGp₁
  have hp₂_dom : p₂ ∈ linearProjectionDomain G :=
    (mk_mem_linearProjectionDomain_iff G hv₂).mpr hGp₂
  have himg_ne : linearProjection G p₁ ≠ linearProjection G p₂ := by
    rw [linearProjection_mk G hv₁ hGp₁, linearProjection_mk G hv₂ hGp₂]
    intro heq
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℚ _ _ hGp₁ hGp₂).mp heq
    have h0 := congrFun ha 0
    simp [G, coordProjFinThree_apply] at h0
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ himg_ne (congrArg (linearProjection G) h)
  have hX_dom : ({p₁, p₂} : Set (ℙ ℚ (Fin 3 → ℚ))) ⊆ linearProjectionDomain G := by
    rintro x (rfl | rfl)
    · exact hp₁_dom
    · exact hp₂_dom
  have hinj : Set.InjOn (linearProjection G) ({p₁, p₂} : Set (ℙ ℚ (Fin 3 → ℚ))) := by
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · rfl
    · exact (himg_ne hxy).elim
    · exact (himg_ne hxy.symm).elim
    · rfl
  exact ⟨G, {p₁, p₂}, hG_eq, ⟨p₁, by simp, p₂, by simp, hp₁₂⟩, hX_dom, hinj,
    (injOn_linearProjection_iff_disjoint_secantSet hX_dom).mp hinj⟩

/-- Concrete negative witness in `ℙ ℚ (Fin 3 → ℚ)` for coordinate projection
`[x : y : z] ↦ [x : y]` from center `[0 : 0 : 1]`: a `2`-point subset
`X ⊆ linearProjectionDomain G` (`[1 : 0 : 0]` and `[1 : 0 : 1]`) whose secant line passes through
`[0 : 0 : 1]`, causing `linearProjection G` to identify the two points. -/
theorem exists_nontrivial_not_injOn_linearProjection_rat :
    ∃ (G : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) (X : Set (ℙ ℚ (Fin 3 → ℚ))),
      (∀ v, G v = ![v 0, v 1]) ∧
      (∃ p₁ ∈ X, ∃ p₂ ∈ X, p₁ ≠ p₂) ∧
      X ⊆ linearProjectionDomain G ∧
      ¬ Set.InjOn (linearProjection G) X ∧
      ¬ Disjoint (secantSet X)
        ((LinearMap.ker G).projectivization : Set (ℙ ℚ (Fin 3 → ℚ))) := by
  let G := coordProjFinThree ℚ
  have hG_eq : ∀ v : Fin 3 → ℚ, G v = ![v 0, v 1] := fun v ↦ by
    ext i
    fin_cases i <;> rfl
  have hv₁ : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hv₂ : (![1, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  let p₁ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, 0, 0] hv₁
  let p₂ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, 0, 1] hv₂
  have hGp₁ : G ![1, 0, 0] ≠ 0 := fun h ↦ by
    simpa [G, coordProjFinThree_apply] using congrFun h 0
  have hGp₂ : G ![1, 0, 1] ≠ 0 := fun h ↦ by
    simpa [G, coordProjFinThree_apply] using congrFun h 0
  have hp₁_dom : p₁ ∈ linearProjectionDomain G :=
    (mk_mem_linearProjectionDomain_iff G hv₁).mpr hGp₁
  have hp₂_dom : p₂ ∈ linearProjectionDomain G :=
    (mk_mem_linearProjectionDomain_iff G hv₂).mpr hGp₂
  have hp₁₂ : p₁ ≠ p₂ := by
    intro heq
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℚ _ _ hv₁ hv₂).mp heq
    have h0 := congrFun ha 0
    have h2 := congrFun ha 2
    simp at h0 h2
    linarith
  have hX_dom : ({p₁, p₂} : Set (ℙ ℚ (Fin 3 → ℚ))) ⊆ linearProjectionDomain G := by
    rintro x (rfl | rfl)
    · exact hp₁_dom
    · exact hp₂_dom
  have himg_eq : linearProjection G p₁ = linearProjection G p₂ := by
    rw [linearProjection_mk G hv₁ hGp₁, linearProjection_mk G hv₂ hGp₂, mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext i
    fin_cases i <;> simp [G, coordProjFinThree_apply]
  have hnot_inj : ¬ Set.InjOn (linearProjection G) ({p₁, p₂} : Set (ℙ ℚ (Fin 3 → ℚ))) :=
    fun hinj ↦ hp₁₂ (hinj (by simp) (by simp) himg_eq)
  exact ⟨G, {p₁, p₂}, hG_eq, ⟨p₁, by simp, p₂, by simp, hp₁₂⟩, hX_dom, hnot_inj,
    mt (injOn_linearProjection_iff_disjoint_secantSet hX_dom).mpr hnot_inj⟩

end RationalWitnesses

end Projectivization
