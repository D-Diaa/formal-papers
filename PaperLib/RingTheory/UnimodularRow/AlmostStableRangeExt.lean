module

public import PaperLib.RingTheory.UnimodularRow.BassStableRange
public import Mathlib.RingTheory.Bezout

import TauCeti.RingTheory.Ideal.Quotient.Coprime
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Almost Stable Range One and Quotients of Bézout Domains

A commutative ring $R$ has **almost stable range one** (`Ring.HasAlmostStableRangeOne R`, also
known in the literature as stable range $1.5$ or almost Bass stable range one) if whenever
$a, b, c \in R$ satisfy $c \neq 0$ and $(a, b, c) = R$, there exists $r \in R$ such that
$a + b r$ is coprime to $c$. Equivalently, every proper quotient $R / (c)$ by a nonzero principal
ideal has Bass stable range one (`Ring.HasStableRangeOne`).

While the ring of integers $\mathbb{Z}$ fails Bass stable range one, every principal ideal domain
satisfies almost stable range one, every ring of almost stable range one has Bass stable range at
most $2$, and over any Bézout integral domain of almost stable range one every residue class in
$R / (m)$ ($m \neq 0$) factors as the residue of $\gcd(c, m)$ times a unit.

## Main declarations

- **Quotient unit and divisibility lemmas**:
  `Ideal.Quotient.isUnit_mk_span_singleton_iff`, `Ideal.Quotient.exists_dvd_of_dvd_mk`.
- **Almost stable range one (`Ring.HasAlmostStableRangeOne`)**:
  `Ring.HasAlmostStableRangeOne`, `Ring.hasAlmostStableRangeOne_iff`,
  `Ring.HasAlmostStableRangeOne.quotient_span`,
  `Ring.hasAlmostStableRangeOne_iff_forall_hasStableRangeOne_quotient`,
  `Ring.HasAlmostStableRangeOne.of_hasStableRangeOne`,
  `Ring.HasAlmostStableRangeOne.of_surjective`, `Ring.hasAlmostStableRangeOne_congr`,
  `Ring.HasAlmostStableRangeOne.hasStableRange_two`.
- **Principal ideal domains, witnesses, and stable-range-one association**:
  `Ring.HasAlmostStableRangeOne.of_isPrincipalIdealRing_isDomain`,
  `Ring.hasAlmostStableRangeOne_int`, `Ring.not_hasAlmostStableRangeOne_int_poly`,
  `Ring.HasStableRangeOne.associated_of_dvd_of_dvd`,
  `Ring.HasStableRangeOne.associated_iff_dvd_and_dvd`.
- **Unit-GCD factorization and annihilators in quotients of Bézout domains**:
  `IsBezout.exists_isUnit_quotient_gcd_mul`,
  `IsBezout.annihilator_mk_span_singleton_of_span_eq`,
  `IsBezout.annihilator_mk_span_singleton`.
-/

public section

universe u v

/-! ### Quotient units and divisibility lifting -/

namespace Ideal.Quotient

/-- In the quotient $R / (m)$ of a commutative ring $R$, the residue class of $x \in R$ is a
unit if and only if $x$ and $m$ are coprime in $R$. -/
theorem isUnit_mk_span_singleton_iff {R : Type u} [CommRing R] {m x : R} :
    IsUnit (Ideal.Quotient.mk (Ideal.span {m}) x) ↔ IsCoprime x m := by
  rw [Ideal.Quotient.isUnit_mk_iff, ← Ideal.span_insert, Ideal.eq_top_iff_one,
    Ideal.mem_span_pair]
  rfl

/-- Any divisibility relation $\overline{a} \mid \overline{b}$ in a quotient ring $R / I$ lifts to
a representative $b' \in R$ congruent to $b$ modulo $I$ such that $a \mid b'$ in $R$. -/
theorem exists_dvd_of_dvd_mk {R : Type u} [CommRing R] (I : Ideal R) {a b : R}
    (h : Ideal.Quotient.mk I a ∣ Ideal.Quotient.mk I b) :
    ∃ b' : R, Ideal.Quotient.mk I b' = Ideal.Quotient.mk I b ∧ a ∣ b' := by
  rcases h with ⟨q, hq⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a * c, by rw [map_mul, hq], dvd_mul_right a c⟩

end Ideal.Quotient

/-! ### Almost stable range one, quotient characterization, and permanence -/

namespace Ring

/-- A commutative ring $R$ has **almost stable range one** (stable range $1.5$) if for every
unimodular triple $(a, b, c) \in R^3$ with $c \neq 0$, there exists $r \in R$ such that
$a + b r$ is coprime to $c$. -/
class HasAlmostStableRangeOne (R : Type u) [CommRing R] : Prop where
  /-- Every unimodular triple $(a, b, c) \in R^3$ with $c \neq 0$ admits $r \in R$ with
  `IsCoprime (a + b * r) c`. -/
  exists_isCoprime_add_mul :
    ∀ {a b c : R}, c ≠ 0 → Ideal.span {a, b, c} = ⊤ → ∃ r : R, IsCoprime (a + b * r) c

/-- Unfolding characterization of `Ring.HasAlmostStableRangeOne`. -/
@[simp, grind =]
theorem hasAlmostStableRangeOne_iff {R : Type u} [CommRing R] :
    HasAlmostStableRangeOne R ↔
      ∀ {a b c : R}, c ≠ 0 → Ideal.span {a, b, c} = ⊤ → ∃ r : R, IsCoprime (a + b * r) c :=
  ⟨fun h ↦ h.exists_isCoprime_add_mul, fun h ↦ ⟨h⟩⟩

/-- If $R$ has almost stable range one and $c \in R$ is nonzero, then the quotient ring $R / (c)$
has Bass stable range one. -/
theorem HasAlmostStableRangeOne.quotient_span {R : Type u} [CommRing R]
    [HasAlmostStableRangeOne R] {c : R} (hc : c ≠ 0) :
    HasStableRangeOne (R ⧸ Ideal.span {c}) := by
  rw [hasStableRangeOne_iff]
  intro a' b' x' hxab
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
  have hmem : 1 - (x * a + b) ∈ Ideal.span {c} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_add, map_mul, hxab, sub_self]
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
  have hspan : Ideal.span {a, b, c} = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_insert]
    refine ⟨x, b + c * k, Ideal.mem_span_pair.mpr ⟨1, k, by ring⟩, ?_⟩
    calc
      (1 : R) = (x * a + b) + (1 - (x * a + b)) := by ring
      _ = x * a + (b + c * k) := by rw [hk]; ring
  obtain ⟨r, hr⟩ := HasAlmostStableRangeOne.exists_isCoprime_add_mul hc hspan
  refine ⟨Ideal.Quotient.mk (Ideal.span {c}) r, ?_⟩
  have hunit := Ideal.Quotient.isUnit_mk_span_singleton_iff.mpr hr
  have heq :
      Ideal.Quotient.mk (Ideal.span {c}) (a + b * r) =
        Ideal.Quotient.mk (Ideal.span {c}) a +
          Ideal.Quotient.mk (Ideal.span {c}) r * Ideal.Quotient.mk (Ideal.span {c}) b := by
    simp only [map_add, map_mul, mul_comm b r]
  rwa [← heq]

/-- A commutative ring $R$ has almost stable range one if and only if $R / (c)$ has Bass stable
range one for every nonzero $c \in R$. -/
theorem hasAlmostStableRangeOne_iff_forall_hasStableRangeOne_quotient {R : Type u} [CommRing R] :
    HasAlmostStableRangeOne R ↔ ∀ c : R, c ≠ 0 → HasStableRangeOne (R ⧸ Ideal.span {c}) := by
  refine ⟨fun _ c hc ↦ HasAlmostStableRangeOne.quotient_span hc, fun h ↦ ⟨fun {a b c} hc hs ↦ ?_⟩⟩
  have h1 : (1 : R) ∈ Ideal.span {a, b, c} := hs ▸ Submodule.mem_top
  obtain ⟨x, z, hz, hxz⟩ := Ideal.mem_span_insert.mp h1
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hz
  let q := Ideal.Quotient.mk (Ideal.span {c})
  have hq : q x * q a + q (u * b) = 1 := by
    have hc0 : q c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c)
    calc
      q x * q a + q (u * b) = q (x * a + (u * b + v * c)) := by
        simp only [q, map_add, map_mul, hc0, mul_zero, add_zero]
      _ = q 1 := by rw [huv, ← hxz]
      _ = 1 := map_one q
  obtain ⟨y', hy'⟩ := (h c hc).exists_isUnit_add_mul hq
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective y'
  refine ⟨y * u, Ideal.Quotient.isUnit_mk_span_singleton_iff.mp ?_⟩
  have heq : q (a + b * (y * u)) = q a + y' * q (u * b) := by
    rw [← hy]
    simp only [q, map_add, map_mul]
    ring
  rwa [heq]

/-- Every commutative ring of Bass stable range one has almost stable range one. -/
instance HasAlmostStableRangeOne.of_hasStableRangeOne {R : Type u} [CommRing R]
    [HasStableRangeOne R] : HasAlmostStableRangeOne R := by
  rw [hasAlmostStableRangeOne_iff_forall_hasStableRangeOne_quotient]
  intro c _
  have : HasStableRange 1 R := HasStableRange.of_hasStableRangeOne
  have : HasStableRange 1 (R ⧸ Ideal.span {c}) :=
    HasStableRange.of_surjective (Ideal.Quotient.mk (Ideal.span {c}))
      Ideal.Quotient.mk_surjective
  exact hasStableRange_one_iff.mp inferInstance

/-- Surjective ring homomorphisms preserve almost stable range one. -/
theorem HasAlmostStableRangeOne.of_surjective {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [HasAlmostStableRangeOne R] (f : R →+* S) (hf : Function.Surjective f) :
    HasAlmostStableRangeOne S := by
  rw [hasAlmostStableRangeOne_iff_forall_hasStableRangeOne_quotient]
  intro c' hc'
  obtain ⟨c, rfl⟩ := hf c'
  have hc : c ≠ 0 := fun h0 ↦ hc' (by rw [h0, map_zero])
  have : HasStableRange 1 (R ⧸ Ideal.span {c}) :=
    hasStableRange_one_iff.mpr (HasAlmostStableRangeOne.quotient_span hc)
  have hle : Ideal.span {c} ≤ (Ideal.span {f c}).comap f := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self (f c)
  let g : R ⧸ Ideal.span {c} →+* S ⧸ Ideal.span {f c} :=
    Ideal.quotientMap (Ideal.span {f c}) f hle
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := hf s
    exact ⟨Ideal.Quotient.mk (Ideal.span {c}) r, Ideal.quotientMap_mk⟩
  have : HasStableRange 1 (S ⧸ Ideal.span {f c}) := HasStableRange.of_surjective g hg
  exact hasStableRange_one_iff.mp inferInstance

/-- Ring-isomorphic commutative rings simultaneously satisfy or fail almost stable range one. -/
theorem hasAlmostStableRangeOne_congr {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : HasAlmostStableRangeOne R ↔ HasAlmostStableRangeOne S :=
  ⟨fun _ ↦ HasAlmostStableRangeOne.of_surjective e.toRingHom e.surjective,
    fun _ ↦ HasAlmostStableRangeOne.of_surjective e.symm.toRingHom e.symm.surjective⟩

/-- Every commutative ring of almost stable range one has Bass stable range at most $2$. -/
instance HasAlmostStableRangeOne.hasStableRange_two {R : Type u} [CommRing R]
    [HasAlmostStableRangeOne R] : HasStableRange 2 R := by
  rw [hasStableRange_iff_normalized]
  intro a x b hab
  have hdot : x 0 * a 0 + x 1 * a 1 + b = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hab
  by_cases ha1 : a 1 = 0
  · refine ⟨![0, 1], ![x 0, 1], ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, one_mul]
    simpa [ha1] using hdot
  · have hspan : Ideal.span {a 0, b, a 1} = ⊤ := by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_insert]
      refine ⟨x 0, b + x 1 * a 1, Ideal.mem_span_pair.mpr ⟨1, x 1, by ring⟩, ?_⟩
      rw [← hdot]
      ring
    obtain ⟨r, hr⟩ := HasAlmostStableRangeOne.exists_isCoprime_add_mul ha1 hspan
    rcases hr with ⟨u₀, u₁, hu⟩
    refine ⟨![r, 0], ![u₀, u₁], ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero]
    rw [mul_comm r b]
    exact hu

/-! ### Principal ideal domains, witnesses, and stable-range-one association -/

private lemma prime_dvd_finset_prod {R ι : Type*} [CommMonoidWithZero R] {p : R}
    (hp : Prime p) (s : Finset ι) (f : ι → R) (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at h
    rcases hp.dvd_or_dvd h with hpi | hps
    · exact ⟨i, Finset.mem_insert_self i s, hpi⟩
    · obtain ⟨j, hj, hpj⟩ := ih hps
      exact ⟨j, Finset.mem_insert_of_mem hj, hpj⟩

/-- Every principal ideal domain has almost stable range one. -/
instance HasAlmostStableRangeOne.of_isPrincipalIdealRing_isDomain {R : Type u} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] : HasAlmostStableRangeOne R := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  refine ⟨fun {a b c} hc hspan ↦ ?_⟩
  let S₂ : Finset R :=
    (UniqueFactorizationMonoid.normalizedFactors c).toFinset.filter fun p ↦ ¬ p ∣ a
  let r : R := ∏ q ∈ S₂, q
  have hnotdvd : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors c, ¬ p ∣ a + b * r := by
    intro p hp
    have hpPrime : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
    have hpc : p ∣ c := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
    by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := by
        intro hpb
        have hle : Ideal.span {a, b, c} ≤ Ideal.span {p} := by
          rw [Ideal.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
            Set.singleton_subset_iff]
          exact ⟨Ideal.mem_span_singleton.mpr hpa, Ideal.mem_span_singleton.mpr hpb,
            Ideal.mem_span_singleton.mpr hpc⟩
        rw [hspan, top_le_iff, Ideal.span_singleton_eq_top] at hle
        exact hpPrime.not_isUnit hle
      have hpr : ¬ p ∣ r := by
        intro hpr
        obtain ⟨q, hqS₂, hpq⟩ := prime_dvd_finset_prod hpPrime S₂ id hpr
        have hqc : q ∈ UniqueFactorizationMonoid.normalizedFactors c :=
          Multiset.mem_toFinset.mp (Finset.mem_filter.mp hqS₂).1
        have hqa : ¬ q ∣ a := (Finset.mem_filter.mp hqS₂).2
        exact hqa (UniqueFactorizationMonoid.normalizedFactors_eq_of_dvd c p hp q hqc hpq ▸ hpa)
      intro hsum
      have hbr : p ∣ b * r := (dvd_add_right hpa).mp hsum
      rcases hpPrime.dvd_or_dvd hbr with hpb' | hpr'
      · exact hpb hpb'
      · exact hpr hpr'
    · have hpS₂ : p ∈ S₂ := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hp, hpa⟩
      have hpr : p ∣ r := Finset.dvd_prod_of_mem _ hpS₂
      intro hsum
      exact hpa ((dvd_add_left (dvd_mul_of_dvd_right hpr b)).mp hsum)
  refine ⟨r, IsRelPrime.isCoprime fun d hda hdc ↦ ?_⟩
  by_contra hdu
  have hd0 : d ≠ 0 := fun h0 ↦ hc (zero_dvd_iff.mp (h0 ▸ hdc))
  obtain ⟨p', hp'irr, hp'd⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd0
  obtain ⟨q, hqc, hp'q⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hc hp'irr (hp'd.trans hdc)
  exact hnotdvd q hqc (hp'q.symm.dvd.trans (hp'd.trans hda))

/-- Concrete `[Nontrivial]` witness: the ring of integers $\mathbb{Z}$ has almost stable range
one (even though it fails Bass stable range one). -/
theorem hasAlmostStableRangeOne_int : HasAlmostStableRangeOne ℤ :=
  HasAlmostStableRangeOne.of_isPrincipalIdealRing_isDomain

/-- Concrete negative witness: the polynomial ring $\mathbb{Z}[X]$ does not have almost stable
range one, because $(2, 5, X) = \mathbb{Z}[X]$ yet evaluating $2 + 5 r$ at $0$ can never produce a
unit in $\mathbb{Z}$. -/
theorem not_hasAlmostStableRangeOne_int_poly : ¬ HasAlmostStableRangeOne (Polynomial ℤ) := by
  intro h
  have hspan : Ideal.span {(2 : Polynomial ℤ), 5, Polynomial.X} = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_insert]
    refine ⟨-2, 5, Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩, by ring⟩
  obtain ⟨r, u, v, huv⟩ :=
    h.exists_isCoprime_add_mul Polynomial.X_ne_zero hspan
  have heval := congrArg (Polynomial.evalRingHom (0 : ℤ)) huv
  simp only [map_add, map_mul, map_ofNat, map_one, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, mul_zero, add_zero] at heval
  have hunit : IsUnit (2 + 5 * Polynomial.eval 0 r) :=
    isUnit_iff_exists_inv'.mpr ⟨Polynomial.eval 0 u, heval⟩
  rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> omega

/-- **Mutual divisibility implies association under stable range one**: in any commutative ring
$R$ with `Ring.HasStableRangeOne R`, if $a \mid b$ and $b \mid a$, then $a$ and $b$ are
associated. -/
theorem HasStableRangeOne.associated_of_dvd_of_dvd {R : Type u} [CommRing R]
    [HasStableRangeOne R] {a b : R} (hab : a ∣ b) (hba : b ∣ a) : Associated a b := by
  rcases hab with ⟨x, rfl⟩
  rcases hba with ⟨y, hy⟩
  obtain ⟨r, hu⟩ :=
    HasStableRangeOne.exists_isUnit_add_mul (a := x) (b := 1 - y * x) (x := y) (by ring)
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨u, ?_⟩
  calc
    a * (u : R) = a * (x + r * (1 - y * x)) := by rw [hu_eq]
    _ = a * x + r * (a - (a * x) * y) := by ring
    _ = a * x := by rw [← hy, sub_self, mul_zero, add_zero]

/-- In any commutative ring $R$ with `Ring.HasStableRangeOne R`, two elements are associated if
and only if each divides the other. -/
theorem HasStableRangeOne.associated_iff_dvd_and_dvd {R : Type u} [CommRing R]
    [HasStableRangeOne R] {a b : R} : Associated a b ↔ a ∣ b ∧ b ∣ a :=
  ⟨fun h ↦ ⟨h.dvd, h.symm.dvd⟩,
    fun ⟨hab, hba⟩ ↦ HasStableRangeOne.associated_of_dvd_of_dvd hab hba⟩

end Ring

/-! ### Unit-GCD factorization and annihilators in quotients of Bézout domains -/

namespace IsBezout

/-- Over a Bézout domain $R$ with almost stable range one, for every nonzero $m \in R$ and every
$c \in R$, there exists $e \in R$ whose residue class modulo $(m)$ is a unit and satisfies
$\overline{c} = \overline{\gcd(c, m)} \cdot \overline{e}$ in $R / (m)$. -/
theorem exists_isUnit_quotient_gcd_mul {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm : m ≠ 0) (c : R) :
    ∃ e : R, IsUnit (Ideal.Quotient.mk (Ideal.span {m}) e) ∧
      Ideal.Quotient.mk (Ideal.span {m}) c =
        Ideal.Quotient.mk (Ideal.span {m}) (IsBezout.gcd c m) *
          Ideal.Quotient.mk (Ideal.span {m}) e := by
  obtain ⟨c', hc'⟩ := IsBezout.gcd_dvd_left c m
  obtain ⟨m', hm'⟩ := IsBezout.gcd_dvd_right c m
  obtain ⟨u, v, huv⟩ := IsBezout.gcd_eq_sum c m
  have hg0 : IsBezout.gcd c m ≠ 0 := fun h0 ↦ hm (by rw [hm', h0, zero_mul])
  have hcop : u * c' + v * m' = 1 := by
    apply mul_left_cancel₀ hg0
    calc
      IsBezout.gcd c m * (u * c' + v * m') =
          u * (IsBezout.gcd c m * c') + v * (IsBezout.gcd c m * m') := by ring
      _ = u * c + v * m := by rw [← hc', ← hm']
      _ = IsBezout.gcd c m * 1 := by rw [huv, mul_one]
  have hspan : Ideal.span {c', m', m} = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_insert]
    exact ⟨u, v * m', Ideal.mem_span_pair.mpr ⟨v, 0, by ring⟩, hcop.symm⟩
  obtain ⟨r, hr⟩ := Ring.HasAlmostStableRangeOne.exists_isCoprime_add_mul hm hspan
  refine ⟨c' + m' * r, Ideal.Quotient.isUnit_mk_span_singleton_iff.mpr hr, ?_⟩
  have hmul : IsBezout.gcd c m * (c' + m' * r) - c ∈ Ideal.span {m} := by
    refine Ideal.mem_span_singleton.mpr ⟨r, ?_⟩
    calc
      IsBezout.gcd c m * (c' + m' * r) - c =
          IsBezout.gcd c m * c' + (IsBezout.gcd c m * m') * r - c := by ring
      _ = m * r := by rw [← hc', ← hm']; ring
  have hq : Ideal.Quotient.mk (Ideal.span {m}) (IsBezout.gcd c m * (c' + m' * r)) =
      Ideal.Quotient.mk (Ideal.span {m}) c :=
    Ideal.Quotient.eq.mpr hmul
  simpa only [map_mul] using hq.symm

/-- In the quotient $R / (m)$ of an integral domain $R$ ($m \neq 0$), if $(\mu) = (c, m)$ and
$\mu \alpha = m$, then the annihilator ideal of $\overline{c}$ in $R / (m)$ is generated by
$\overline{\alpha}$. -/
theorem annihilator_mk_span_singleton_of_span_eq {R : Type u} [CommRing R] [IsDomain R]
    {m : R} (hm : m ≠ 0) {c μ α : R}
    (hspan : Ideal.span {μ} = Ideal.span {c, m}) (hα : μ * α = m) :
    (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {Ideal.Quotient.mk (Ideal.span {m}) c} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {m}) α} := by
  have hμ0 : μ ≠ 0 := fun h0 ↦ hm (by rw [← hα, h0, zero_mul])
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.mp
    (hspan ▸ Ideal.subset_span (by simp) : c ∈ Ideal.span {μ})
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp
    (hspan ▸ Ideal.mem_span_singleton_self μ : μ ∈ Ideal.span {c, m})
  have hcop : u * c' + v * α = 1 := by
    apply mul_left_cancel₀ hμ0
    calc
      μ * (u * c' + v * α) = u * (μ * c') + v * (μ * α) := by ring
      _ = u * c + v * m := by rw [← hc', ← hα]
      _ = μ * 1 := by rw [huv, mul_one]
  ext xbar
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, Ideal.mem_span_singleton,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro hdiv
    have hmul_dvd : α ∣ x * c' := by
      rw [← mul_dvd_mul_iff_left hμ0, hα]
      calc
        m ∣ x * c := hdiv
        _ = μ * (x * c') := by rw [hc']; ring
    have hαx : α ∣ x := by
      have hx : x = u * (x * c') + (x * v) * α := by
        calc
          x = x * (u * c' + v * α) := by rw [hcop, mul_one]
          _ = u * (x * c') + (x * v) * α := by ring
      rw [hx]
      exact dvd_add (dvd_mul_of_dvd_right hmul_dvd u) (dvd_mul_left α (x * v))
    exact map_dvd (Ideal.Quotient.mk (Ideal.span {m})) hαx
  · intro hqdiv
    obtain ⟨x', hx'q, hαx'⟩ := Ideal.Quotient.exists_dvd_of_dvd_mk (Ideal.span {m}) hqdiv
    have hdiff : m ∣ x - x' := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hx'q, sub_self]
    have hα_diff : α ∣ x - x' := dvd_trans ⟨μ, by rw [← hα, mul_comm]⟩ hdiff
    have hαx : α ∣ x := by
      rw [show x = x' + (x - x') by ring]
      exact dvd_add hαx' hα_diff
    rw [← hα, hc']
    calc
      μ * α ∣ μ * (x * c') := mul_dvd_mul_left μ (dvd_mul_of_dvd_left hαx c')
      _ = x * (μ * c') := by ring

/-- In the quotient $R / (m)$ of a Bézout domain $R$ ($m \neq 0$), if
$\gcd(c, m) \cdot \alpha = m$, then the annihilator ideal of $\overline{c}$ in $R / (m)$ is
generated by $\overline{\alpha}$. -/
theorem annihilator_mk_span_singleton {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    {m : R} (hm : m ≠ 0) (c α : R) (hα : IsBezout.gcd c m * α = m) :
    (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {Ideal.Quotient.mk (Ideal.span {m}) c} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {m}) α} :=
  annihilator_mk_span_singleton_of_span_eq hm (IsBezout.span_gcd c m) hα

end IsBezout
