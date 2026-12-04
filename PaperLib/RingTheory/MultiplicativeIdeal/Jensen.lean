module

public import PaperLib.RingTheory.Bezout.Basic
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import PaperLib.RingTheory.MultiplicativeIdeal.StarOperation
public import Mathlib.RingTheory.Polynomial.ContentIdeal

import PaperLib.RingTheory.MultiplicativeIdeal.DedekindMertens

/-!
# Jensen's Ideal-Lattice Calculus, Gauss–Tsang Content Multiplicativity, and the $t$-Operation

Let $R$ be an integral domain with fraction field $K$. This module establishes the ideal-lattice,
colon-ideal, polynomial-content, and star-operation characterizations of Prüfer domains due to
Jensen (1963), Krull (1936), Gilmer (1967), Tsang (1965), Gilmer–Hoffmann (1975), and Griffin
(1967):

1. **Invertible integral ideals**: cleared-denominator criterion $I M = (d)$ ($d \ne 0$), order
   reflection $I A \le I B \iff A \le B$, intersection distributivity $I (A \sqcap B) = I A \sqcap
   I B$, and colon-over-sum distributivity under ideal lattice distributivity.
2. **Jensen's lattice, product, colon, and cancellation laws**: equivalence of `IsPruferDomain R`
   with lattice distributivity of `Ideal R`, $(I \sqcup J)(I \sqcap J) = I J$, global
   $I (J \sqcap L) = I J \sqcap I L$, comaximality of opposite colon ideals, colon distributivity
   over sums and finite intersections, and left cancellation of nonzero finitely generated ideals.
3. **Gauss–Tsang–Gilmer–Hoffmann theorem, Krull–Gilmer power sums, Griffin's $t$-criterion, and
   $\mathbb{Z}[X]$ witnesses**: unconditional equivalence of `IsPruferDomain R` with
   $c(f g) = c(f) c(g)$; power-sum laws $(I \sqcup J)^n = I^n \sqcup J^n$ and $(a, b)^2 = (a^2,
   b^2)$ and their converses over integrally closed domains; collapse of finitary star operations
   and $t$ to $\bot = d$ with Griffin's characterization; and $\mathbb{Z}[X]$ failure witnesses.

## Main declarations

- `Ideal.isUnit_coeIdeal_iff_exists_mul_eq_span_singleton`,
  `Ideal.mul_le_mul_iff_of_isUnit_coeIdeal`, `Ideal.mul_inf_of_isUnit_coeIdeal`,
  `Ideal.sup_colon_of_isUnit_coeIdeal`: cleared-denominator invertibility criterion and order,
  intersection, and colon calculus for invertible ideals.
- `IsPruferDomain.inf_sup_eq`, `IsPruferDomain.distribLatticeIdeal`, `IsPruferDomain.sup_inf_eq`,
  `isPruferDomain_iff_inf_sup_eq`, `isPruferDomain_iff_sup_inf_eq`,
  `IsPruferDomain.sup_mul_inf_eq`, `isPruferDomain_iff_sup_mul_inf_eq`,
  `IsPruferDomain.mul_inf_eq`, `isPruferDomain_iff_mul_inf_eq`,
  `isPruferDomain_iff_divColon_sup_eq_top`, `isPruferDomain_iff_fg_colon_sup_eq_top`,
  `IsPruferDomain.sup_colon_of_fg`, `IsPruferDomain.colon_inf_of_fg`,
  `IsPruferDomain.mul_left_cancel_of_fg`, `isPruferDomain_iff_fg_mul_left_cancel`: Jensen's
  ideal-lattice, sum-intersection product, multiplication-intersection, colon, and cancellation
  characterizations of Prüfer domains.
- `IsPruferDomain.contentIdeal_mul`, `isPruferDomain_iff_forall_contentIdeal_mul`,
  `IsPruferDomain.sup_pow_eq`, `IsPruferDomain.span_pair_sq_eq`,
  `isPruferDomain_iff_forall_sup_pow_eq`, `isPruferDomain_iff_forall_span_pair_sq_eq`,
  `isPruferDomain_iff_forall_mul_mem_span_pair_sq`: unconditional Gauss–Tsang–Gilmer–Hoffmann
  content multiplicativity theorem and Krull–Gilmer ideal power-sum characterizations.
- `FractionalIdeal.StarOperation.eq_bot_of_isFinitary_of_isPruferDomain`,
  `FractionalIdeal.tStarOperation_eq_bot_of_isPruferDomain`,
  `FractionalIdeal.isTClosed_of_isPruferDomain`,
  `isPruferDomain_iff_tStarOperation_eq_bot_and_forall_fg_isStarInvertible`,
  `Polynomial.sup_inf_lt_of_intPoly`, `Polynomial.sup_mul_inf_lt_of_intPoly`: triviality of
  finitary star operations and the $t$-operation over Prüfer domains, Griffin's characterization,
  and concrete non-Prüfer counterexamples on $\mathbb{Z}[X]$.
-/

public section

open scoped nonZeroDivisors Polynomial Pointwise

/-! ### Calculus of invertible integral ideals -/

namespace Ideal

section CommRing

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

private lemma exists_eq_mul_of_le_of_isUnit_coeIdeal {I U : Ideal R}
    (hI : IsUnit (I : FractionalIdeal R⁰ K)) (hU : U ≤ I) :
    ∃ J : Ideal R, U = I * J := by
  have hle : (U : FractionalIdeal R⁰ K) * ↑hI.unit⁻¹ ≤ 1 := by
    calc (U : FractionalIdeal R⁰ K) * ↑hI.unit⁻¹
        ≤ (I : FractionalIdeal R⁰ K) * ↑hI.unit⁻¹ := by gcongr
      _ = 1 := hI.mul_val_inv
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  refine ⟨J, FractionalIdeal.coeIdeal_injective' (P := K) le_rfl ?_⟩
  dsimp only
  rw [FractionalIdeal.coeIdeal_mul, hJ, mul_left_comm, hI.mul_val_inv, mul_one]

/-- **Order reflection for invertible ideals**: if an ideal `I` of a commutative ring `R` is
invertible as a fractional ideal in a total ring of fractions `K` of `R`, then `I * A ≤ I * B` if
and only if `A ≤ B` for all ideals `A, B` of `R`. -/
theorem mul_le_mul_iff_of_isUnit_coeIdeal {I A B : Ideal R}
    (hI : IsUnit (I : FractionalIdeal R⁰ K)) :
    I * A ≤ I * B ↔ A ≤ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_right h I⟩
  rw [← FractionalIdeal.coeIdeal_le_coeIdeal K] at h ⊢
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul] at h
  calc (A : FractionalIdeal R⁰ K)
      = ↑hI.unit⁻¹ * ((I : FractionalIdeal R⁰ K) * A) := by
        rw [← mul_assoc, hI.val_inv_mul, one_mul]
    _ ≤ ↑hI.unit⁻¹ * ((I : FractionalIdeal R⁰ K) * B) := by gcongr
    _ = B := by rw [← mul_assoc, hI.val_inv_mul, one_mul]

private lemma mul_left_cancel_of_isUnit_coeIdeal_aux {I A B : Ideal R}
    (hI : IsUnit (I : FractionalIdeal R⁰ K)) (h : I * A = I * B) : A = B :=
  le_antisymm ((mul_le_mul_iff_of_isUnit_coeIdeal hI).mp h.le)
    ((mul_le_mul_iff_of_isUnit_coeIdeal hI).mp h.ge)

/-- **Distributivity of multiplication over intersection for invertible ideals**: if `I` is
invertible as a fractional ideal in `K`, then `I * (A ⊓ B) = I * A ⊓ I * B` for all ideals `A, B`
of `R`. -/
theorem mul_inf_of_isUnit_coeIdeal {I : Ideal R} (hI : IsUnit (I : FractionalIdeal R⁰ K))
    (A B : Ideal R) :
    I * (A ⊓ B) = I * A ⊓ I * B := by
  refine le_antisymm (le_inf (mul_le_mul_right inf_le_left I) (mul_le_mul_right inf_le_right I)) ?_
  have hleI : I * A ⊓ I * B ≤ I := inf_le_left.trans Ideal.mul_le_left
  obtain ⟨J, hJ⟩ := exists_eq_mul_of_le_of_isUnit_coeIdeal hI hleI
  have hJA : J ≤ A := (mul_le_mul_iff_of_isUnit_coeIdeal hI).mp (hJ ▸ inf_le_left)
  have hJB : J ≤ B := (mul_le_mul_iff_of_isUnit_coeIdeal hI).mp (hJ ▸ inf_le_right)
  exact hJ.trans_le (mul_le_mul_right (le_inf hJA hJB) I)

/-- **Colon distributivity over sums for invertible ideals**: if `I` is invertible as a fractional
ideal in `K` and `Ideal R` satisfies `∀ U V W : Ideal R, U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W)`, then
`(A ⊔ B).colon (I : Set R) = A.colon (I : Set R) ⊔ B.colon (I : Set R)` for all ideals `A, B` of
`R`. -/
theorem sup_colon_of_isUnit_coeIdeal {I : Ideal R} (hI : IsUnit (I : FractionalIdeal R⁰ K))
    (hdistrib : ∀ U V W : Ideal R, U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W)) (A B : Ideal R) :
    (A ⊔ B).colon (I : Set R) = A.colon (I : Set R) ⊔ B.colon (I : Set R) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (Submodule.colon_mono le_sup_left Set.Subset.rfl)
      (Submodule.colon_mono le_sup_right Set.Subset.rfl))
  have hIx : I * Ideal.span {x} ≤ A ⊔ B := by
    rw [Ideal.mul_le]
    intro y hy z hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hxy : x * y ∈ A ⊔ B := Submodule.mem_colon.mp hx y hy
    simpa only [show y * (r * x) = r * (x * y) by ring] using (A ⊔ B).mul_mem_left r hxy
  let U₁ : Ideal R := (I * Ideal.span {x}) ⊓ A
  let U₂ : Ideal R := (I * Ideal.span {x}) ⊓ B
  obtain ⟨J₁, hJ₁⟩ := exists_eq_mul_of_le_of_isUnit_coeIdeal hI (U := U₁)
    (inf_le_left.trans Ideal.mul_le_left)
  obtain ⟨J₂, hJ₂⟩ := exists_eq_mul_of_le_of_isUnit_coeIdeal hI (U := U₂)
    (inf_le_left.trans Ideal.mul_le_left)
  have hIx_eq : I * Ideal.span {x} = I * (J₁ ⊔ J₂) := by
    calc I * Ideal.span {x}
        = (I * Ideal.span {x}) ⊓ (A ⊔ B) := (inf_eq_left.mpr hIx).symm
      _ = U₁ ⊔ U₂ := hdistrib (I * Ideal.span {x}) A B
      _ = I * J₁ ⊔ I * J₂ := by rw [hJ₁, hJ₂]
      _ = I * (J₁ ⊔ J₂) := (Submodule.mul_sup I J₁ J₂).symm
  have hspan_eq : Ideal.span {x} = J₁ ⊔ J₂ :=
    mul_left_cancel_of_isUnit_coeIdeal_aux hI hIx_eq
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ :=
    Submodule.mem_sup.mp (hspan_eq ▸ Ideal.mem_span_singleton_self x)
  have hx₁A : x₁ ∈ A.colon (I : Set R) := Submodule.mem_colon.mpr fun y hy ↦ by
    have hyx : y * x₁ ∈ U₁ := by rw [hJ₁]; exact Submodule.mul_mem_mul hy hx₁
    exact smul_eq_mul x₁ y ▸ mul_comm y x₁ ▸ hyx.2
  have hx₂B : x₂ ∈ B.colon (I : Set R) := Submodule.mem_colon.mpr fun y hy ↦ by
    have hyx : y * x₂ ∈ U₂ := by rw [hJ₂]; exact Submodule.mul_mem_mul hy hx₂
    exact smul_eq_mul x₂ y ▸ mul_comm y x₂ ▸ hyx.2
  exact Submodule.mem_sup.mpr ⟨x₁, hx₁A, x₂, hx₂B, rfl⟩

end CommRing

section Domain

variable {R K : Type*} [CommRing R] [IsDomain R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- **Cleared-denominator criterion for invertible ideals**: over an integral domain `R` with
fraction ring `K`, an ideal `I` of `R` is invertible as a fractional ideal in `K` if and only if
there exist an ideal `M` of `R` and a nonzero element `d ∈ R` such that `I * M = Ideal.span {d}`. -/
theorem isUnit_coeIdeal_iff_exists_mul_eq_span_singleton {I : Ideal R} :
    IsUnit (I : FractionalIdeal R⁰ K) ↔
      ∃ (M : Ideal R) (d : R), d ≠ 0 ∧ I * M = Ideal.span {d} := by
  constructor
  · intro hI
    have : Nontrivial K := (IsFractionRing.injective R K).nontrivial
    have h10 : (1 : FractionalIdeal R⁰ K) ≠ 0 := fun h0 ↦
      one_ne_zero ((FractionalIdeal.mem_zero_iff R⁰).mp (h0 ▸ FractionalIdeal.one_mem_one R⁰))
    have : Nontrivial (FractionalIdeal R⁰ K) := ⟨⟨1, 0, h10⟩⟩
    have hIne : I ≠ ⊥ := by
      rintro rfl
      exact hI.ne_zero FractionalIdeal.coeIdeal_bot
    obtain ⟨d, hdI, hd0⟩ := (Submodule.ne_bot_iff I).mp hIne
    obtain ⟨M, hEq⟩ :=
      exists_eq_mul_of_le_of_isUnit_coeIdeal hI ((Ideal.span_singleton_le_iff_mem I).mpr hdI)
    exact ⟨M, d, hd0, hEq.symm⟩
  · rintro ⟨M, d, hd0, hEq⟩
    have hd_unit : IsUnit (Ideal.span {d} : FractionalIdeal R⁰ K) := by
      rw [FractionalIdeal.coeIdeal_span_singleton]
      exact (IsLocalization.map_units K ⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd0⟩).map _
    rw [← hEq, FractionalIdeal.coeIdeal_mul] at hd_unit
    exact (IsUnit.mul_iff.mp hd_unit).1

end Domain

end Ideal

/-! ### Jensen's ideal-lattice, product, colon, and cancellation characterizations -/

section JensenLatticeColon

private lemma span_pair_mul_inf_le_span_mul {R : Type*} [CommRing R] (a b : R) :
    Ideal.span {a, b} * (Ideal.span {a} ⊓ Ideal.span {b}) ≤ Ideal.span {a * b} := by
  rw [Ideal.span_insert, Submodule.sup_mul]
  refine sup_le ?_ ?_
  · exact (mul_le_mul_right inf_le_right _).trans_eq (Ideal.span_singleton_mul_span_singleton a b)
  · exact (mul_le_mul_right inf_le_left _).trans_eq
      ((Ideal.span_singleton_mul_span_singleton b a).trans (by rw [mul_comm]))

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma isPruferDomain_of_forall_span_pair_mul_inf_eq
    (h : ∀ a b : R, Ideal.span {a, b} * (Ideal.span {a} ⊓ Ideal.span {b}) = Ideal.span {a * b}) :
    IsPruferDomain R := by
  rw [isPruferDomain_iff_span_pair_isUnit (FractionRing R)]
  intro a b hab
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    refine Ideal.isUnit_coeIdeal_iff_exists_mul_eq_span_singleton.mpr ⟨⊤, b, hb, ?_⟩
    simp [ha]
  · by_cases hb : b = 0
    · refine Ideal.isUnit_coeIdeal_iff_exists_mul_eq_span_singleton.mpr ⟨⊤, a, ha, ?_⟩
      simp [hb]
    · exact Ideal.isUnit_coeIdeal_iff_exists_mul_eq_span_singleton.mpr
        ⟨Ideal.span {a} ⊓ Ideal.span {b}, a * b, mul_ne_zero ha hb, h a b⟩

/-- Over a Prüfer domain `R`, binary intersection of ideals distributes over binary supremum:
`I ⊓ (J ⊔ L) = (I ⊓ J) ⊔ (I ⊓ L)`. -/
theorem IsPruferDomain.inf_sup_eq [IsPruferDomain R] (I J L : Ideal R) :
    I ⊓ (J ⊔ L) = (I ⊓ J) ⊔ (I ⊓ L) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))
  obtain ⟨j, hj, l, hl, rfl⟩ := Submodule.mem_sup.mp hx.2
  obtain ⟨e₀, f₀, hef, ⟨q₁, hlj⟩, ⟨q₂, hjl⟩⟩ :=
    PaperLib.exists_add_eq_one_and_dvd_mul_of_valuationRing_atPrime
      IsPruferDomain.valuationRing_atMaximalSpectrum j l
  have hfx : f₀ * (j + l) ∈ I ⊓ J := by
    refine ⟨I.mul_mem_left f₀ hx.1, ?_⟩
    rw [mul_add, hjl, mul_comm j q₂]
    exact add_mem (J.mul_mem_left f₀ hj) (J.mul_mem_left q₂ hj)
  have hex : e₀ * (j + l) ∈ I ⊓ L := by
    refine ⟨I.mul_mem_left e₀ hx.1, ?_⟩
    rw [mul_add, hlj, mul_comm l q₁]
    exact add_mem (L.mul_mem_left q₁ hl) (L.mul_mem_left e₀ hl)
  have hx_eq : f₀ * (j + l) + e₀ * (j + l) = j + l := by linear_combination (j + l) * hef
  exact Submodule.mem_sup.mpr ⟨f₀ * (j + l), hfx, e₀ * (j + l), hex, hx_eq⟩

/-- The lattice of ideals `Ideal R` of a Prüfer domain `R` forms a distributive lattice
(`DistribLattice`). Defined explicitly via `DistribLattice.ofInfSupLe` to avoid global lattice
instance diamonds. -/
@[instance_reducible]
def IsPruferDomain.distribLatticeIdeal [IsPruferDomain R] : DistribLattice (Ideal R) :=
  DistribLattice.ofInfSupLe fun I J L ↦ (IsPruferDomain.inf_sup_eq I J L).le

/-- Over a Prüfer domain `R`, binary supremum of ideals distributes over binary intersection:
`I ⊔ (J ⊓ L) = (I ⊔ J) ⊓ (I ⊔ L)`. -/
theorem IsPruferDomain.sup_inf_eq [IsPruferDomain R] (I J L : Ideal R) :
    I ⊔ (J ⊓ L) = (I ⊔ J) ⊓ (I ⊔ L) :=
  let _ : DistribLattice (Ideal R) := IsPruferDomain.distribLatticeIdeal
  sup_inf_left I J L

/-- **Comaximality of opposite divisibility colon ideals**: an integral domain `R` is a Prüfer
domain if and only if `PaperLib.Ideal.divColon a b ⊔ PaperLib.Ideal.divColon b a = ⊤` for all
`a, b : R`. -/
theorem isPruferDomain_iff_divColon_sup_eq_top :
    IsPruferDomain R ↔
      ∀ a b : R, PaperLib.Ideal.divColon a b ⊔ PaperLib.Ideal.divColon b a = ⊤ := by
  refine ⟨fun _ a b ↦ PaperLib.Ideal.divColon_sup_divColon_eq_top_of_preValuationRing_atPrime
    (fun M ↦ (IsPruferDomain.valuationRing_atMaximalSpectrum M).toPreValuationRing) b a,
    fun h ↦ isPruferDomain_of_forall_span_pair_mul_inf_eq fun a b ↦
      le_antisymm (span_pair_mul_inf_le_span_mul a b) ?_⟩
  rw [Ideal.span_singleton_le_iff_mem]
  have h1 : (1 : R) ∈ PaperLib.Ideal.divColon b a ⊔ PaperLib.Ideal.divColon a b :=
    h b a ▸ Submodule.mem_top
  obtain ⟨e₀, he₀, f₀, hf₀, hef⟩ := Submodule.mem_sup.mp h1
  have hea : e₀ * a ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
    ⟨Ideal.mem_span_singleton'.mpr ⟨e₀, rfl⟩,
      Ideal.mem_span_singleton.mpr (PaperLib.Ideal.mem_divColon_iff.mp he₀)⟩
  have hfb : f₀ * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
    ⟨Ideal.mem_span_singleton.mpr (PaperLib.Ideal.mem_divColon_iff.mp hf₀),
      Ideal.mem_span_singleton'.mpr ⟨f₀, rfl⟩⟩
  have ha_mem : a ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
  have hb_mem : b ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
  have hab_eq : a * b = b * (e₀ * a) + a * (f₀ * b) := by linear_combination -a * b * hef
  rw [hab_eq]
  exact add_mem (Submodule.mul_mem_mul hb_mem hea) (Submodule.mul_mem_mul ha_mem hfb)

/-- **Jensen's lattice distributivity criterion (`⊓` over `⊔`)**: an integral domain `R` is a
Prüfer domain if and only if `I ⊓ (J ⊔ L) = (I ⊓ J) ⊔ (I ⊓ L)` for all ideals `I, J, L` of `R`. -/
theorem isPruferDomain_iff_inf_sup_eq :
    IsPruferDomain R ↔ ∀ I J L : Ideal R, I ⊓ (J ⊔ L) = (I ⊓ J) ⊔ (I ⊓ L) := by
  refine ⟨fun _ ↦ IsPruferDomain.inf_sup_eq, fun h ↦ isPruferDomain_iff_divColon_sup_eq_top.mpr ?_⟩
  intro a b
  by_cases hab : a + b = 0
  · have hdvd : a ∣ b := ⟨-1, by linear_combination hab⟩
    rw [PaperLib.Ideal.divColon_eq_top_iff.mpr hdvd, top_sup_eq]
  · have hmem : a + b ∈ Ideal.span {a + b} ⊓ (Ideal.span {a} ⊔ Ideal.span {b}) :=
      ⟨Ideal.mem_span_singleton_self (a + b),
        add_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))⟩
    rw [h] at hmem
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx.1
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy.1
    have hrs : r + s = 1 := mul_right_cancel₀ hab (by linear_combination hxy)
    have hr : r ∈ PaperLib.Ideal.divColon a b := by
      rw [PaperLib.Ideal.mem_divColon_iff, ← Ideal.mem_span_singleton,
        show r * b = r * (a + b) - r * a by ring]
      exact sub_mem hx.2 (Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩)
    have hs : s ∈ PaperLib.Ideal.divColon b a := by
      rw [PaperLib.Ideal.mem_divColon_iff, ← Ideal.mem_span_singleton,
        show s * a = s * (a + b) - s * b by ring]
      exact sub_mem hy.2 (Ideal.mem_span_singleton'.mpr ⟨s, rfl⟩)
    rw [Ideal.eq_top_iff_one, ← hrs]
    exact add_mem (Ideal.mem_sup_left hr) (Ideal.mem_sup_right hs)

/-- **Jensen's dual lattice distributivity criterion (`⊔` over `⊓`)**: an integral domain `R` is a
Prüfer domain if and only if `I ⊔ (J ⊓ L) = (I ⊔ J) ⊓ (I ⊔ L)` for all ideals `I, J, L` of `R`. -/
theorem isPruferDomain_iff_sup_inf_eq :
    IsPruferDomain R ↔ ∀ I J L : Ideal R, I ⊔ (J ⊓ L) = (I ⊔ J) ⊓ (I ⊔ L) := by
  refine ⟨fun _ ↦ IsPruferDomain.sup_inf_eq, fun h ↦ isPruferDomain_iff_inf_sup_eq.mpr ?_⟩
  let _ : DistribLattice (Ideal R) :=
    { (inferInstance : Lattice (Ideal R)) with le_sup_inf := fun I J L ↦ (h I J L).symm.le }
  exact fun I J L ↦ inf_sup_left I J L

/-- **Jensen's sum-intersection product formula**: over a Prüfer domain `R`,
`(I ⊔ J) * (I ⊓ J) = I * J` for all ideals `I, J` of `R`. -/
theorem IsPruferDomain.sup_mul_inf_eq [IsPruferDomain R] (I J : Ideal R) :
    (I ⊔ J) * (I ⊓ J) = I * J := by
  refine le_antisymm ?_ (Ideal.mul_le.mpr fun a ha b hb ↦ ?_)
  · rw [Submodule.sup_mul]
    exact sup_le (mul_le_mul_right inf_le_right I)
      ((mul_le_mul_right inf_le_left J).trans_eq (mul_comm J I))
  · obtain ⟨e₀, f₀, hef, ⟨u, he₀a⟩, ⟨v, hf₀b⟩⟩ :=
      PaperLib.exists_add_eq_one_and_dvd_mul_of_valuationRing_atPrime
        IsPruferDomain.valuationRing_atMaximalSpectrum a b
    have hea : e₀ * a ∈ I ⊓ J :=
      ⟨I.mul_mem_left e₀ ha, by rw [he₀a, mul_comm b u]; exact J.mul_mem_left u hb⟩
    have hfb : f₀ * b ∈ I ⊓ J :=
      ⟨by rw [hf₀b, mul_comm a v]; exact I.mul_mem_left v ha, J.mul_mem_left f₀ hb⟩
    have hab_eq : a * b = b * (e₀ * a) + a * (f₀ * b) := by linear_combination -a * b * hef
    rw [hab_eq]
    exact add_mem (Submodule.mul_mem_mul (Ideal.mem_sup_right hb) hea)
      (Submodule.mul_mem_mul (Ideal.mem_sup_left ha) hfb)

/-- **Jensen's sum-intersection product criterion**: an integral domain `R` is a Prüfer domain if
and only if `(I ⊔ J) * (I ⊓ J) = I * J` for all ideals `I, J` of `R`. -/
theorem isPruferDomain_iff_sup_mul_inf_eq :
    IsPruferDomain R ↔ ∀ I J : Ideal R, (I ⊔ J) * (I ⊓ J) = I * J := by
  refine ⟨fun _ ↦ IsPruferDomain.sup_mul_inf_eq,
    fun h ↦ isPruferDomain_of_forall_span_pair_mul_inf_eq fun a b ↦ ?_⟩
  rw [Ideal.span_insert, h, Ideal.span_singleton_mul_span_singleton]

/-- Over a Prüfer domain `R`, ideal multiplication distributes over binary intersection:
`I * (J ⊓ L) = I * J ⊓ I * L` for all (not necessarily finitely generated) ideals `I, J, L` of
`R`. -/
theorem IsPruferDomain.mul_inf_eq [IsPruferDomain R] (I J L : Ideal R) :
    I * (J ⊓ L) = I * J ⊓ I * L := by
  refine le_antisymm
    (le_inf (mul_le_mul_right inf_le_left I) (mul_le_mul_right inf_le_right I))
    fun z ⟨hzJ, hzL⟩ ↦ ?_
  classical
  obtain ⟨T₁, T₁', hT₁, hT₁', hz₁⟩ := Submodule.mem_span_mul_finite_of_mem_mul hzJ
  obtain ⟨T₂, T₂', hT₂, hT₂', hz₂⟩ := Submodule.mem_span_mul_finite_of_mem_mul hzL
  let I₀ : Ideal R := Ideal.span ↑(T₁ ∪ T₂)
  have hI₀_le : I₀ ≤ I := Ideal.span_le.mpr (by
    rw [Finset.coe_union, Set.union_subset_iff]
    exact ⟨hT₁, hT₂⟩)
  have hI₀_fg : I₀.FG := ⟨T₁ ∪ T₂, rfl⟩
  have hzJ₀ : z ∈ I₀ * J := by
    have hsub : ((T₁ : Set R) * (T₁' : Set R) : Set R) ⊆ ((I₀ * J : Ideal R) : Set R) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Submodule.mul_mem_mul
        (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left T₂ hx))) (hT₁' hy)
    exact Submodule.span_le.mpr hsub hz₁
  have hzL₀ : z ∈ I₀ * L := by
    have hsub : ((T₂ : Set R) * (T₂' : Set R) : Set R) ⊆ ((I₀ * L : Ideal R) : Set R) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Submodule.mul_mem_mul
        (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right T₁ hx))) (hT₂' hy)
    exact Submodule.span_le.mpr hsub hz₂
  by_cases hI₀_bot : I₀ = ⊥
  · have hbot : I₀ * J = ⊥ := le_bot_iff.mp (hI₀_bot ▸ Ideal.mul_le_left)
    rw [hbot] at hzJ₀
    exact (Submodule.mem_bot R).mp hzJ₀ ▸ zero_mem _
  · have hu : IsUnit (I₀ : FractionalIdeal R⁰ (FractionRing R)) :=
      IsPruferDomain.isUnit_coeIdeal hI₀_fg hI₀_bot
    have hz₀ : z ∈ I₀ * (J ⊓ L) := by
      rw [Ideal.mul_inf_of_isUnit_coeIdeal hu]
      exact ⟨hzJ₀, hzL₀⟩
    exact (show I₀ * (J ⊓ L) ≤ I * (J ⊓ L) by gcongr) hz₀

/-- **Multiplication-intersection distributivity criterion**: an integral domain `R` is a Prüfer
domain if and only if `I * (J ⊓ L) = I * J ⊓ I * L` for all ideals `I, J, L` of `R`. -/
theorem isPruferDomain_iff_mul_inf_eq :
    IsPruferDomain R ↔ ∀ I J L : Ideal R, I * (J ⊓ L) = I * J ⊓ I * L := by
  refine ⟨fun _ ↦ IsPruferDomain.mul_inf_eq,
    fun h ↦ isPruferDomain_of_forall_span_pair_mul_inf_eq fun a b ↦
      le_antisymm (span_pair_mul_inf_le_span_mul a b) ?_⟩
  rw [Ideal.span_singleton_le_iff_mem, h]
  have ha_mem : a ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
  have hb_mem : b ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
  exact ⟨mul_comm b a ▸ Submodule.mul_mem_mul hb_mem (Ideal.mem_span_singleton_self a),
    Submodule.mul_mem_mul ha_mem (Ideal.mem_span_singleton_self b)⟩

/-- Over a Prüfer domain `R`, colon ideals with respect to a finitely generated ideal `L` distribute
over finite sums: `(I ⊔ J).colon (L : Set R) = I.colon (L : Set R) ⊔ J.colon (L : Set R)`. -/
theorem IsPruferDomain.sup_colon_of_fg [IsPruferDomain R] {L : Ideal R} (hL : L.FG)
    (I J : Ideal R) :
    (I ⊔ J).colon (L : Set R) = I.colon (L : Set R) ⊔ J.colon (L : Set R) := by
  by_cases hLbot : L = ⊥
  · rw [hLbot, Submodule.colon_bot, Submodule.colon_bot, Submodule.colon_bot, top_sup_eq]
  · exact Ideal.sup_colon_of_isUnit_coeIdeal
      (IsPruferDomain.isUnit_coeIdeal (K := FractionRing R) hL hLbot) IsPruferDomain.inf_sup_eq I J

private lemma colon_sup_self_left {S : Type*} [CommRing S] (I J : Ideal S) :
    I.colon ((I ⊔ J : Ideal S) : Set S) = I.colon (J : Set S) := by
  refine le_antisymm (Submodule.colon_mono le_rfl (le_sup_right : J ≤ I ⊔ J)) fun x hx ↦
    Submodule.mem_colon.mpr fun z hz ↦ ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  simpa only [smul_eq_mul, mul_add] using
    add_mem (I.mul_mem_left x hu) (Submodule.mem_colon.mp hx v hv)

/-- **Comaximality of opposite finitely generated colon ideals**: an integral domain `R` is a Prüfer
domain if and only if `I.colon (J : Set R) ⊔ J.colon (I : Set R) = ⊤` for all finitely generated
ideals `I, J` of `R`. -/
theorem isPruferDomain_iff_fg_colon_sup_eq_top :
    IsPruferDomain R ↔
      ∀ ⦃I J : Ideal R⦄, I.FG → J.FG → I.colon (J : Set R) ⊔ J.colon (I : Set R) = ⊤ := by
  refine ⟨fun _ I J hI hJ ↦ ?_, fun h ↦ isPruferDomain_iff_divColon_sup_eq_top.mpr fun a b ↦ ?_⟩
  · have htop : (I ⊔ J).colon ((I ⊔ J : Ideal R) : Set R) = ⊤ :=
      Submodule.colon_eq_top_iff_le.mpr le_rfl
    rw [IsPruferDomain.sup_colon_of_fg (Submodule.FG.sup hI hJ) I J, colon_sup_self_left,
      sup_comm I J, colon_sup_self_left] at htop
    exact htop
  · have hspan := h (Submodule.fg_span_singleton a) (Submodule.fg_span_singleton b)
    rwa [Ideal.colon_span, Ideal.colon_span, ← PaperLib.Ideal.divColon_def,
      ← PaperLib.Ideal.divColon_def] at hspan

/-- Over a Prüfer domain `R`, colon ideals into any ideal `L` convert intersections of finitely
generated ideals `I, J` into sums:
`L.colon ((I ⊓ J : Ideal R) : Set R) = L.colon (I : Set R) ⊔ L.colon (J : Set R)`. -/
theorem IsPruferDomain.colon_inf_of_fg [IsPruferDomain R] {I J : Ideal R} (hI : I.FG)
    (hJ : J.FG) (L : Ideal R) :
    L.colon ((I ⊓ J : Ideal R) : Set R) = L.colon (I : Set R) ⊔ L.colon (J : Set R) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (Submodule.colon_mono le_rfl (inf_le_left : I ⊓ J ≤ I))
      (Submodule.colon_mono le_rfl (inf_le_right : I ⊓ J ≤ J)))
  have htop : I.colon (J : Set R) ⊔ J.colon (I : Set R) = ⊤ :=
    isPruferDomain_iff_fg_colon_sup_eq_top.mp ‹_› hI hJ
  have h1 : (1 : R) ∈ I.colon (J : Set R) ⊔ J.colon (I : Set R) := htop ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  have hxv : x * v ∈ L.colon (I : Set R) := Submodule.mem_colon.mpr fun a ha ↦ by
    have hva : v * a ∈ I ⊓ J := ⟨I.mul_mem_left v ha, Submodule.mem_colon.mp hv a ha⟩
    simpa only [smul_eq_mul, mul_assoc] using Submodule.mem_colon.mp hx (v * a) hva
  have hxu : x * u ∈ L.colon (J : Set R) := Submodule.mem_colon.mpr fun b hb ↦ by
    have hub : u * b ∈ I ⊓ J := ⟨Submodule.mem_colon.mp hu b hb, J.mul_mem_left u hb⟩
    simpa only [smul_eq_mul, mul_assoc] using Submodule.mem_colon.mp hx (u * b) hub
  have hx_eq : x * v + x * u = x := by linear_combination x * huv
  exact Submodule.mem_sup.mpr ⟨x * v, hxv, x * u, hxu, hx_eq⟩

/-- **Left cancellation of nonzero finitely generated ideals**: over a Prüfer domain `R`, if `I` is
finitely generated and `I ≠ ⊥`, then `I * J = I * L` implies `J = L` for all ideals `J, L` of
`R`. -/
theorem IsPruferDomain.mul_left_cancel_of_fg [IsPruferDomain R] {I J L : Ideal R} (hI : I.FG)
    (hne : I ≠ ⊥) (h : I * J = I * L) : J = L :=
  Ideal.mul_left_cancel_of_isUnit_coeIdeal_aux
    (IsPruferDomain.isUnit_coeIdeal (K := FractionRing R) hI hne) h

end JensenLatticeColon

/-! ### Krull–Gilmer ideal power sums and Gauss–Tsang–Gilmer–Hoffmann content multiplicativity -/

section GaussTsangPowerSum

private lemma ideal_le_total_of_valuationRing {V : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] (A B : Ideal V) : A ≤ B ∨ B ≤ A := by
  by_contra! h
  obtain ⟨⟨x, hxA, hxB⟩, ⟨y, hyB, hyA⟩⟩ := Set.not_subset.mp h.1, Set.not_subset.mp h.2
  rcases ValuationRing.dvd_total x y with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact hyA (A.mul_mem_right q hxA)
  · exact hxB (B.mul_mem_right q hyB)

section PruferPowerContent

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Krull–Gilmer power-sum identity**: over a Prüfer domain `R`, `(I ⊔ J) ^ n = I ^ n ⊔ J ^ n` for
all ideals `I, J` of `R` and every `n : ℕ`. -/
theorem IsPruferDomain.sup_pow_eq [IsPruferDomain R] (I J : Ideal R) (n : ℕ) :
    (I ⊔ J) ^ n = I ^ n ⊔ J ^ n := by
  refine le_antisymm (fun z hz ↦ ?_)
    (sup_le (pow_le_pow_left' le_sup_left n) (pow_le_pow_left' le_sup_right n))
  refine PaperLib.Ideal.mem_of_forall_maximalSpectrum_exists_notMem_mul_mem
    (I ^ n ⊔ J ^ n) fun M ↦ ?_
  let V := Localization.AtPrime M.asIdeal
  have : M.asIdeal.IsPrime := M.isMaximal.isPrime
  have : ValuationRing V := IsPruferDomain.valuationRing_atMaximalSpectrum M
  let f : R →+* V := algebraMap R V
  have hmap_le : ((I ⊔ J) ^ n).map f ≤ (I ^ n ⊔ J ^ n).map f := by
    rw [Ideal.map_pow, Ideal.map_sup, Ideal.map_sup, Ideal.map_pow, Ideal.map_pow]
    rcases ideal_le_total_of_valuationRing (I.map f) (J.map f) with hle | hle
    · rw [sup_eq_right.mpr hle]; exact le_sup_right
    · rw [sup_eq_left.mpr hle]; exact le_sup_left
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff M.asIdeal.primeCompl V
    (I ^ n ⊔ J ^ n) z).mp (hmap_le (Ideal.mem_map_of_mem f hz))

/-- Over a Prüfer domain `R`, `Ideal.span {a, b} ^ 2 = Ideal.span {a ^ 2, b ^ 2}` for all
`a, b : R`. -/
theorem IsPruferDomain.span_pair_sq_eq [IsPruferDomain R] (a b : R) :
    Ideal.span {a, b} ^ 2 = Ideal.span {a ^ 2, b ^ 2} := by
  rw [Ideal.span_insert, IsPruferDomain.sup_pow_eq, Ideal.span_singleton_pow,
    Ideal.span_singleton_pow, ← Ideal.span_insert]

/-- Over a Prüfer domain `R`, polynomial content ideals are multiplicative:
`(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for all `f, g : R[X]`. -/
theorem IsPruferDomain.contentIdeal_mul [IsPruferDomain R] (f g : R[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  by_cases hf : f = 0
  · rw [hf, zero_mul, Polynomial.contentIdeal_zero]
    exact (le_bot_iff.mp Ideal.mul_le_left).symm
  · have hne : f.contentIdeal ≠ ⊥ := fun hbot ↦ hf <| by
      ext n
      simpa using (Submodule.eq_bot_iff _).mp hbot _ (f.coeff_mem_contentIdeal n)
    exact Polynomial.contentIdeal_mul_of_isUnit_coeIdeal
      (IsPruferDomain.isUnit_coeIdeal (K := FractionRing R) f.contentIdeal_FG hne) g

end PruferPowerContent

section IntegrallyClosedPowerSum

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

/-- **Elementwise quadratic criterion over integrally closed domains**: an integrally closed domain
`R` is a Prüfer domain if and only if `a * b ∈ Ideal.span {a ^ 2, b ^ 2}` for all `a, b : R`. -/
theorem isPruferDomain_iff_forall_mul_mem_span_pair_sq :
    IsPruferDomain R ↔ ∀ a b : R, a * b ∈ Ideal.span {a ^ 2, b ^ 2} := by
  refine ⟨fun h a b ↦ ?_, fun h ↦ isPruferDomain_iff_divColon_sup_eq_top.mpr fun a b ↦ ?_⟩
  · rw [← @IsPruferDomain.span_pair_sq_eq R _ _ h a b, sq]
    exact Submodule.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · by_cases ha : a = 0
    · rw [ha, PaperLib.Ideal.divColon_zero_right, sup_top_eq]
    · obtain ⟨r, t, hrt⟩ := Ideal.mem_span_pair.mp (h a b)
      let K := FractionRing R
      have haK : algebraMap R K a ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
      let η : K := algebraMap R K (t * b) / algebraMap R K a
      let p : R[X] := Polynomial.X ^ 2 + (Polynomial.C (r * t) - Polynomial.X)
      have hp_monic : p.Monic := Polynomial.monic_X_pow_add (by compute_degree!)
      have hp_eval : Polynomial.eval₂ (algebraMap R K) η p = 0 := by
        have hmul : (η ^ 2 + (algebraMap R K (r * t) - η)) * (algebraMap R K a) ^ 2 = 0 := by
          dsimp only [η]
          rw [div_pow, add_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 haK),
            sq (algebraMap R K a), ← mul_assoc (_ / _), div_mul_cancel₀ _ haK]
          simp only [← map_pow, ← map_mul, ← map_sub, ← map_add]
          have hzero : (t * b) ^ 2 + (r * t * (a * a) - t * b * a) =
              t * (r * a ^ 2 + t * b ^ 2 - a * b) := by ring
          rw [hzero, sub_eq_zero.mpr hrt, mul_zero, map_zero]
        have hroot := (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 haK)
        simpa [p, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C] using hroot
      obtain ⟨u, hu⟩ := (isIntegrallyClosed_iff K).mp ‹_› ⟨p, hp_monic, hp_eval⟩
      have hua : u * a = t * b := IsFractionRing.injective R K <| by
        rw [map_mul, hu, div_mul_cancel₀ _ haK]
      have hub : (1 - u) * b = a * r := mul_left_cancel₀ ha <| by
        calc a * ((1 - u) * b) = a * b - (u * a) * b := by ring
          _ = a * b - t * b ^ 2 := by rw [hua]; ring
          _ = r * a ^ 2 := by linear_combination -hrt
          _ = a * (a * r) := by ring
      have h1u : 1 - u ∈ PaperLib.Ideal.divColon a b :=
        PaperLib.Ideal.mem_divColon_iff.mpr ⟨r, hub⟩
      have hu_mem : u ∈ PaperLib.Ideal.divColon b a :=
        PaperLib.Ideal.mem_divColon_iff.mpr ⟨t, by linear_combination hua⟩
      rw [Ideal.eq_top_iff_one, show (1 : R) = (1 - u) + u by ring]
      exact add_mem (Ideal.mem_sup_left h1u) (Ideal.mem_sup_right hu_mem)

/-- **Two-generator square criterion over integrally closed domains**: an integrally closed domain
`R` is a Prüfer domain if and only if `Ideal.span {a, b} ^ 2 = Ideal.span {a ^ 2, b ^ 2}` for all
`a, b : R`. -/
theorem isPruferDomain_iff_forall_span_pair_sq_eq :
    IsPruferDomain R ↔ ∀ a b : R, Ideal.span {a, b} ^ 2 = Ideal.span {a ^ 2, b ^ 2} := by
  refine ⟨fun _ ↦ IsPruferDomain.span_pair_sq_eq,
    fun h ↦ isPruferDomain_iff_forall_mul_mem_span_pair_sq.mpr fun a b ↦ ?_⟩
  rw [← h a b, sq]
  exact Submodule.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

/-- **Krull–Gilmer power-sum criterion over integrally closed domains**: an integrally closed domain
`R` is a Prüfer domain if and only if `(I ⊔ J) ^ n = I ^ n ⊔ J ^ n` for all ideals `I, J` of `R` and
every `n : ℕ`. -/
theorem isPruferDomain_iff_forall_sup_pow_eq :
    IsPruferDomain R ↔ ∀ (I J : Ideal R) (n : ℕ), (I ⊔ J) ^ n = I ^ n ⊔ J ^ n := by
  refine ⟨fun _ ↦ IsPruferDomain.sup_pow_eq,
    fun h ↦ isPruferDomain_iff_forall_span_pair_sq_eq.mpr fun a b ↦ ?_⟩
  rw [Ideal.span_insert, h _ _ 2, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    ← Ideal.span_insert]

end IntegrallyClosedPowerSum

section UnconditionalGaussTsang

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma span_pair_pow_succ_eq_pow_mul_span_of_eval₂_eq_zero {M : R[X]} (hM : M.Monic)
    {m : ℕ} (hdeg : M.natDegree = m + 1) {a b : R} (ha : a ≠ 0)
    (heval : Polynomial.eval₂ (algebraMap R (FractionRing R))
      (algebraMap R (FractionRing R) b / algebraMap R (FractionRing R) a) M = 0) :
    Ideal.span {a, b} ^ m * Ideal.span {a, b} = Ideal.span {a, b} ^ m * Ideal.span {a} := by
  let K := FractionRing R
  have haK : algebraMap R K a ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  have hsumK : ∑ i ∈ Finset.range (m + 2),
      algebraMap R K (M.coeff i) * (algebraMap R K b / algebraMap R K a) ^ i = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, hdeg] at heval
    exact heval
  have hmulK : ∑ i ∈ Finset.range (m + 2),
      algebraMap R K (M.coeff i * b ^ i * a ^ (m + 1 - i)) = 0 := by
    have h0 := congrArg (· * (algebraMap R K a) ^ (m + 1)) hsumK
    rw [zero_mul, Finset.sum_mul] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (algebraMap R K a) ^ (m + 1) =
        (algebraMap R K a) ^ i * (algebraMap R K a) ^ (m + 1 - i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [div_pow, mul_assoc (algebraMap R K (M.coeff i)), hpow,
      ← mul_assoc ((algebraMap R K b) ^ i / _), div_mul_cancel₀ _ (pow_ne_zero i haK)]
    simp only [map_mul, map_pow]
    ring
  have hsumR : ∑ i ∈ Finset.range (m + 2), M.coeff i * b ^ i * a ^ (m + 1 - i) = 0 :=
    IsFractionRing.injective R K (by simpa only [map_sum, map_zero] using hmulK)
  have hb_pow : b ^ (m + 1) =
      -∑ i ∈ Finset.range (m + 1), M.coeff i * b ^ i * a ^ (m + 1 - i) := by
    rw [Finset.sum_range_succ, ← hdeg, hM.coeff_natDegree, hdeg, Nat.sub_self, pow_zero, one_mul,
      mul_one, add_eq_zero_iff_neg_eq] at hsumR
    exact hsumR.symm
  have hb_mem : b ^ (m + 1) ∈ Ideal.span {a} * Ideal.span {a, b} ^ m := by
    rw [hb_pow]
    refine neg_mem (Submodule.sum_mem _ fun i hi ↦ ?_)
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : m + 1 - i = (m - i) + 1 := by omega
    have ha_in : a ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
    have hb_in : b ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
    have hprod_mem : b ^ i * a ^ (m - i) ∈ Ideal.span ({a, b} : Set R) ^ m := by
      have hp := Submodule.mul_mem_mul (Ideal.pow_mem_pow hb_in i) (Ideal.pow_mem_pow ha_in (m - i))
      rwa [← pow_add, Nat.add_sub_of_le hi_le] at hp
    have hterm : M.coeff i * b ^ i * a ^ (m + 1 - i) =
        a * (M.coeff i * (b ^ i * a ^ (m - i))) := by
      rw [hsub, pow_succ]
      ring
    rw [hterm]
    exact Submodule.mul_mem_mul (Ideal.mem_span_singleton_self a)
      ((Ideal.span {a, b} ^ m).mul_mem_left (M.coeff i) hprod_mem)
  refine le_antisymm ?_ (by gcongr; exact Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
  calc Ideal.span {a, b} ^ m * Ideal.span {a, b}
      = (Ideal.span {b} ⊔ Ideal.span {a}) ^ (m + 1) := by
        rw [← pow_succ, ← Ideal.span_insert, Set.pair_comm]
    _ ≤ Ideal.span {b} ^ (m + 1) ⊔
          Ideal.span {a} * (Ideal.span {b} ⊔ Ideal.span {a}) ^ m :=
        Ideal.sup_pow_succ_le (Ideal.span {b}) (Ideal.span {a}) m
    _ = Ideal.span {b ^ (m + 1)} ⊔ Ideal.span {a} * Ideal.span {a, b} ^ m := by
        rw [Ideal.span_singleton_pow, ← Ideal.span_insert, Set.pair_comm]
    _ ≤ Ideal.span {a} * Ideal.span {a, b} ^ m :=
        sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hb_mem) le_rfl
    _ = Ideal.span {a, b} ^ m * Ideal.span {a} := mul_comm _ _

private lemma isIntegrallyClosed_of_span_pair_cancel
    (hcancel : ∀ (M : R[X]), M.Monic → ∀ {m : ℕ}, M.natDegree = m + 1 → ∀ {a b : R}, a ≠ 0 →
      Polynomial.eval₂ (algebraMap R (FractionRing R))
        (algebraMap R (FractionRing R) b / algebraMap R (FractionRing R) a) M = 0 →
      ∀ ⦃J₁ J₂ : Ideal R⦄, Ideal.span {a, b} * J₁ = Ideal.span {a, b} * J₂ → J₁ = J₂) :
    IsIntegrallyClosed R := by
  let K := FractionRing R
  refine (isIntegrallyClosed_iff K).mpr fun {x} ⟨M, hM, heval⟩ ↦ ?_
  obtain ⟨b, ⟨a, ha_mem, rfl⟩⟩ := IsFractionRing.div_surjective R x
  have ha : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha_mem
  have haK : algebraMap R K a ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha_mem
  have hdeg_ne : M.natDegree ≠ 0 := fun h0 ↦ by
    rw [Polynomial.eq_one_of_monic_natDegree_zero hM h0, Polynomial.eval₂_one] at heval
    exact one_ne_zero heval
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg_ne
  have hpow := span_pair_pow_succ_eq_pow_mul_span_of_eval₂_eq_zero hM hm ha heval
  have heq : Ideal.span {a, b} = Ideal.span {a} :=
    Ideal.pow_mul_left_cancel (hcancel M hM hm ha heval) m hpow
  have hb_mem : b ∈ Ideal.span {a} := heq ▸ Ideal.subset_span (by simp)
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hb_mem
  exact ⟨q, by rw [map_mul, mul_div_cancel_right₀ _ haK]⟩

/-- **Left cancellation characterization of Prüfer domains**: an integral domain `R` is a Prüfer
domain if and only if left multiplication by every nonzero finitely generated ideal cancels on
ideals of `R`. -/
theorem isPruferDomain_iff_fg_mul_left_cancel :
    IsPruferDomain R ↔
      ∀ ⦃I J L : Ideal R⦄, I.FG → I ≠ ⊥ → I * J = I * L → J = L := by
  refine ⟨fun _ _ _ _ hI hne h ↦ IsPruferDomain.mul_left_cancel_of_fg hI hne h, fun hc ↦ ?_⟩
  have hclosed : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_span_pair_cancel fun _ _ _ _ {a b} ha _ _ _ h ↦ by
      classical
      have hfg : (Ideal.span ({a, b} : Set R)).FG := ⟨{a, b}, by simp⟩
      have hne : Ideal.span ({a, b} : Set R) ≠ ⊥ := fun hbot ↦
        ha (Ideal.span_eq_bot.mp hbot a (by simp))
      exact hc hfg hne h
  refine isPruferDomain_iff_forall_span_pair_sq_eq.mpr fun a b ↦ ?_
  by_cases hab : Ideal.span ({a, b} : Set R) = ⊥
  · have ha0 : a = 0 := Ideal.span_eq_bot.mp hab a (by simp)
    have hb0 : b = 0 := Ideal.span_eq_bot.mp hab b (by simp)
    simp [ha0, hb0]
  · classical
    have hfg : (Ideal.span ({a, b} : Set R)).FG := ⟨{a, b}, by simp⟩
    exact (hc hfg hab (by rw [Ideal.span_pair_mul_span_pair_sq, pow_succ'])).symm

/-- **Unconditional Gauss–Tsang–Gilmer–Hoffmann Theorem**: an integral domain `R` (without assuming
`IsIntegrallyClosed R` a priori) is a Prüfer domain if and only if
`(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for all polynomials `f, g : R[X]`. -/
theorem isPruferDomain_iff_forall_contentIdeal_mul :
    IsPruferDomain R ↔ ∀ f g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  refine ⟨fun _ ↦ IsPruferDomain.contentIdeal_mul, fun hgauss ↦ ?_⟩
  let K := FractionRing R
  have hclosed : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_span_pair_cancel fun M hM {m} _ {a b} ha heval ↦ by
      have haK : algebraMap R K a ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
      let x : K := algebraMap R K b / algebraMap R K a
      have hroot : (M.map (algebraMap R K)).IsRoot x := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map]
        exact heval
      obtain ⟨Q, hMQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      obtain ⟨⟨d, hd_mem⟩, hd⟩ :=
        IsLocalization.exist_integer_multiples R⁰ (Finset.range (Q.natDegree + 1)) Q.coeff
      have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
      choose c hc using fun i : Finset.range (Q.natDegree + 1) ↦ hd i.1 i.2
      let g : R[X] := ∑ i ∈ (Finset.range (Q.natDegree + 1)).attach, Polynomial.monomial i.1 (c i)
      have hg_map : g.map (algebraMap R K) = Polynomial.C (algebraMap R K d) * Q := by
        rw [Polynomial.map_sum]
        calc ∑ i ∈ (Finset.range (Q.natDegree + 1)).attach,
                (Polynomial.monomial i.1 (c i)).map (algebraMap R K)
            = ∑ i ∈ (Finset.range (Q.natDegree + 1)).attach,
                Polynomial.monomial i.1 (algebraMap R K d * Q.coeff i.1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Polynomial.map_monomial, hc i, Algebra.smul_def]
          _ = ∑ i ∈ Finset.range (Q.natDegree + 1),
                Polynomial.C (algebraMap R K d) * Polynomial.monomial i (Q.coeff i) := by
              rw [Finset.sum_attach (Finset.range (Q.natDegree + 1))
                (fun j ↦ Polynomial.monomial j (algebraMap R K d * Q.coeff j))]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Polynomial.C_mul_monomial]
          _ = Polynomial.C (algebraMap R K d) * Q := by
              rw [← Finset.mul_sum, ← Polynomial.as_sum_range]
      let f : R[X] := -(Polynomial.C b - Polynomial.C a * Polynomial.X)
      have hfg_eq : f * g = Polynomial.C (a * d) * M := by
        refine Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K) ?_
        have hf_map :
            f.map (algebraMap R K) =
              Polynomial.C (algebraMap R K a) * (Polynomial.X - Polynomial.C x) := by
          have hax : algebraMap R K a * x = algebraMap R K b := mul_div_cancel₀ _ haK
          rw [show f = Polynomial.C a * Polynomial.X - Polynomial.C b by simp [f],
            Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Polynomial.map_C, mul_sub, ← Polynomial.C_mul, hax]
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hf_map, hg_map, map_mul,
          Polynomial.C_mul, hMQ]
        ring
      have hcontent := congrArg Polynomial.contentIdeal hfg_eq
      rw [hgauss f g, Polynomial.contentIdeal_neg, Polynomial.contentIdeal_C_sub_C_mul_X,
        Set.pair_comm b a, Polynomial.contentIdeal_C_mul, hM.contentIdeal_eq_top,
        ← Ideal.one_eq_top, mul_one] at hcontent
      have hu : IsUnit (Ideal.span {a, b} : FractionalIdeal R⁰ K) :=
        Ideal.isUnit_coeIdeal_iff_exists_mul_eq_span_singleton.mpr
          ⟨g.contentIdeal, a * d, mul_ne_zero ha hd0, hcontent⟩
      exact fun _ _ ↦ Ideal.mul_left_cancel_of_isUnit_coeIdeal_aux hu
  refine isPruferDomain_iff_forall_span_pair_sq_eq.mpr fun a b ↦ ?_
  have hprod :=
    hgauss (Polynomial.C a + Polynomial.C b * Polynomial.X)
      (Polynomial.C a - Polynomial.C b * Polynomial.X)
  rw [Polynomial.contentIdeal_C_add_C_mul_X_mul_C_sub_C_mul_X,
    Polynomial.contentIdeal_C_add_C_mul_X, Polynomial.contentIdeal_C_sub_C_mul_X, ← sq] at hprod
  exact hprod.symm

end UnconditionalGaussTsang

end GaussTsangPowerSum

/-! ### Finitary star operations, Griffin's $t$-criterion, and $\mathbb{Z}[X]$ witnesses -/

namespace FractionalIdeal

section StarTriviality

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a Prüfer domain `R`, every finitary star operation `s` on `FractionalIdeal R⁰ K` coincides
with the trivial ($d$-) star operation `⊥`. -/
theorem StarOperation.eq_bot_of_isFinitary_of_isPruferDomain [IsPruferDomain R]
    {s : StarOperation R K} (hs : s.IsFinitary) : s = ⊥ := by
  ext I x
  rw [StarOperation.bot_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ s.le_self I hx⟩
  rw [← StarOperation.isFinitary_iff.mp hs] at hx
  obtain ⟨J, hJI, hJFG, hxJ⟩ := StarOperation.mem_finitary_iff.mp hx
  by_cases hJ0 : J = 0
  · rw [hJ0, s.map_zero] at hxJ
    exact zero_le I hxJ
  · rw [s.isClosed_of_isUnit (IsPruferDomain.isUnit_fractionalIdeal hJFG hJ0)] at hxJ
    exact hJI hxJ

/-- Over a Prüfer domain `R`, the $t$-operation on `FractionalIdeal R⁰ K` equals `⊥`. -/
theorem tStarOperation_eq_bot_of_isPruferDomain [IsPruferDomain R] :
    tStarOperation R K = ⊥ :=
  StarOperation.eq_bot_of_isFinitary_of_isPruferDomain isFinitary_tStarOperation

/-- Over a Prüfer domain `R`, every fractional ideal in `FractionalIdeal R⁰ K` is $t$-closed. -/
theorem isTClosed_of_isPruferDomain [IsPruferDomain R] (I : FractionalIdeal R⁰ K) :
    IsTClosed I := by
  rw [isTClosed_iff, tStarOperation_eq_bot_of_isPruferDomain, StarOperation.bot_apply]

end StarTriviality

end FractionalIdeal

section GriffinCharacterization

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Griffin's $t$-operation characterization of Prüfer domains**: an integral domain `R` with
fraction field `K` is a Prüfer domain if and only if `FractionalIdeal.tStarOperation R K = ⊥` and
every nonzero finitely generated fractional ideal `I` in `FractionalIdeal R⁰ K` is
$t$-invertible. -/
theorem isPruferDomain_iff_tStarOperation_eq_bot_and_forall_fg_isStarInvertible (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] :
    IsPruferDomain R ↔
      FractionalIdeal.tStarOperation R K = ⊥ ∧
        ∀ I : FractionalIdeal R⁰ K,
          (I : Submodule R K).FG → I ≠ 0 →
            (FractionalIdeal.tStarOperation R K).IsStarInvertible I := by
  refine ⟨fun _ ↦ ⟨FractionalIdeal.tStarOperation_eq_bot_of_isPruferDomain, fun I hfg hne ↦ ?_⟩,
    fun ⟨ht, hinv⟩ ↦ (isPruferDomain_iff_forall_fg_fractionalIdeal K).mpr fun I hfg hne ↦ ?_⟩
  · rw [FractionalIdeal.tStarOperation_eq_bot_of_isPruferDomain,
      FractionalIdeal.StarOperation.isStarInvertible_bot_iff]
    exact IsPruferDomain.isUnit_fractionalIdeal hfg hne
  · have h := hinv I hfg hne
    rwa [ht, FractionalIdeal.StarOperation.isStarInvertible_bot_iff] at h

end GriffinCharacterization

namespace Polynomial

section IntPolyCounterexamples

/-- Concrete failure of ideal lattice distributivity over the non-Prüfer UFD `ℤ[X]`:
`(Ideal.span {2 + X} ⊓ Ideal.span {2}) ⊔ (Ideal.span {2 + X} ⊓ Ideal.span {X})` is strictly
contained in `Ideal.span {2 + X} ⊓ (Ideal.span {2} ⊔ Ideal.span {X})`, witnessed by `2 + X`. -/
theorem sup_inf_lt_of_intPoly :
    (Ideal.span {(2 : Polynomial ℤ) + Polynomial.X} ⊓ Ideal.span {(2 : Polynomial ℤ)}) ⊔
        (Ideal.span {(2 : Polynomial ℤ) + Polynomial.X} ⊓ Ideal.span {Polynomial.X}) <
      Ideal.span {(2 : Polynomial ℤ) + Polynomial.X} ⊓
        (Ideal.span {(2 : Polynomial ℤ)} ⊔ Ideal.span {Polynomial.X}) := by
  refine lt_of_le_of_ne
    (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)) fun heq ↦ ?_
  have hmem : (2 : Polynomial ℤ) + Polynomial.X ∈
      Ideal.span {(2 : Polynomial ℤ) + Polynomial.X} ⊓
        (Ideal.span {(2 : Polynomial ℤ)} ⊔ Ideal.span {Polynomial.X}) :=
    ⟨Ideal.mem_span_singleton_self _,
      add_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))⟩
  rw [← heq] at hmem
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.mp hp₁.1
  obtain ⟨q₂, hq₂⟩ := Ideal.mem_span_singleton.mp hp₂.1
  have h2X_ne : (2 : Polynomial ℤ) + Polynomial.X ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have hq_sum : q₁ + q₂ = 1 := mul_left_cancel₀ h2X_ne <| by
    calc ((2 : Polynomial ℤ) + Polynomial.X) * (q₁ + q₂)
        = p₁ + p₂ := by rw [mul_add, ← hq₁, ← hq₂]
      _ = ((2 : Polynomial ℤ) + Polynomial.X) * 1 := by rw [hp₁₂, mul_one]
  obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton.mp hp₂.2
  have hq₂0 : q₂.eval 0 = 0 := by
    have hev := congrArg (Polynomial.eval 0) (hq₂.symm.trans hr₂)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
      add_zero, zero_mul] at hev
    omega
  have hq₁0 : q₁.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hev := congrArg (Polynomial.eval 0) hq_sum
    simp only [Polynomial.eval_add, Polynomial.eval_one, hq₂0, add_zero] at hev
    exact hev
  obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton.mp hp₁.2
  have hc1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) (hq₁.symm.trans hr₁)
  have hlhs : (((2 : Polynomial ℤ) + Polynomial.X) * q₁).coeff 1 = 2 * q₁.coeff 1 + 1 := by
    rw [add_mul, Polynomial.coeff_add, show (2 : Polynomial ℤ) = Polynomial.C 2 by simp,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hq₁0]
  have hrhs : ((2 : Polynomial ℤ) * r₁).coeff 1 = 2 * r₁.coeff 1 := by
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.coeff_C_mul]
  omega

private lemma coeff_one_mul_of_coeff_zero_eq_zero (r p : Polynomial ℤ) (hp : p.coeff 0 = 0) :
    (r * p).coeff 1 = r.coeff 0 * p.coeff 1 := by
  obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr hp
  rw [show r * (Polynomial.X * q) = Polynomial.X * (r * q) by ring, Polynomial.coeff_X_mul,
    Polynomial.coeff_X_mul, Polynomial.mul_coeff_zero]

/-- Concrete failure of Jensen's sum-intersection product formula over `ℤ[X]`:
`(Ideal.span {2} ⊔ Ideal.span {X}) * (Ideal.span {2} ⊓ Ideal.span {X})` is strictly contained in
`Ideal.span {2} * Ideal.span {X}`, witnessed by `2 * X`. -/
theorem sup_mul_inf_lt_of_intPoly :
    (Ideal.span {(2 : Polynomial ℤ)} ⊔ Ideal.span {Polynomial.X}) *
        (Ideal.span {(2 : Polynomial ℤ)} ⊓ Ideal.span {Polynomial.X}) <
      Ideal.span {(2 : Polynomial ℤ)} * Ideal.span {Polynomial.X} := by
  have hle : (Ideal.span {(2 : Polynomial ℤ)} ⊔ Ideal.span {Polynomial.X}) *
      (Ideal.span {(2 : Polynomial ℤ)} ⊓ Ideal.span {Polynomial.X}) ≤
        Ideal.span {(2 : Polynomial ℤ)} * Ideal.span {Polynomial.X} := by
    rw [Submodule.sup_mul]
    exact sup_le (mul_le_mul_right inf_le_right _)
      ((mul_le_mul_right inf_le_left _).trans_eq (mul_comm _ _))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let S : Ideal (Polynomial ℤ) :=
    { carrier := {p : Polynomial ℤ | p.coeff 0 = 0 ∧ (4 : ℤ) ∣ p.coeff 1}
      zero_mem' := ⟨by simp, by simp⟩
      add_mem' := fun {a b} ha hb ↦
        ⟨by rw [Polynomial.coeff_add, ha.1, hb.1, add_zero],
          by rw [Polynomial.coeff_add]; exact dvd_add ha.2 hb.2⟩
      smul_mem' := fun r {p} hp ↦
        ⟨by rw [smul_eq_mul, Polynomial.mul_coeff_zero, hp.1, mul_zero],
          by rw [smul_eq_mul, coeff_one_mul_of_coeff_zero_eq_zero r p hp.1];
             exact dvd_mul_of_dvd_right hp.2 (r.coeff 0)⟩ }
  have hprod_le : (Ideal.span {(2 : Polynomial ℤ)} ⊔ Ideal.span {Polynomial.X}) *
      (Ideal.span {(2 : Polynomial ℤ)} ⊓ Ideal.span {Polynomial.X}) ≤ S := by
    rw [Ideal.mul_le]
    intro w hw z ⟨hz2, hzX⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨q₀, rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨q₁, rfl⟩ := Ideal.mem_span_singleton.mp hv
    obtain ⟨s₀, rfl⟩ := Ideal.mem_span_singleton.mp hz2
    obtain ⟨s₁, hs₁⟩ := Ideal.mem_span_singleton.mp hzX
    have hz_c0 : ((2 : Polynomial ℤ) * s₀).coeff 0 = 0 := by
      rw [hs₁, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
    have hw_c0 : (2 : ℤ) ∣ ((2 : Polynomial ℤ) * q₀ + Polynomial.X * q₁).coeff 0 := by
      rw [Polynomial.coeff_add, show (2 : Polynomial ℤ) * q₀ = Polynomial.C 2 * q₀ by simp,
        Polynomial.coeff_C_mul, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
        add_zero]
      exact dvd_mul_right 2 _
    have hz_c1 : (2 : ℤ) ∣ ((2 : Polynomial ℤ) * s₀).coeff 1 := by
      rw [show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.coeff_C_mul]
      exact dvd_mul_right 2 _
    refine ⟨by rw [Polynomial.mul_coeff_zero, hz_c0, mul_zero], ?_⟩
    rw [coeff_one_mul_of_coeff_zero_eq_zero _ _ hz_c0]
    simpa only [show (2 : ℤ) * 2 = 4 by norm_num] using mul_dvd_mul hw_c0 hz_c1
  have h2X_mem : (2 : Polynomial ℤ) * Polynomial.X ∈ S :=
    hprod_le (heq ▸ Submodule.mul_mem_mul
      (Ideal.mem_span_singleton_self 2) (Ideal.mem_span_singleton_self Polynomial.X))
  have hc1_2X : ((2 : Polynomial ℤ) * Polynomial.X).coeff 1 = 2 := by
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, mul_one]
  obtain ⟨k, hk⟩ := h2X_mem.2
  omega

end IntPolyCounterexamples

end Polynomial
