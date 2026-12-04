module

public import PaperLib.Analysis.SequenceSpace.WellOrderedSeries.Comparison

import Mathlib.Analysis.PSeries

/-!
# Well-Ordered Series: Rearrangement Invariance and Dieudonné Equivalence

Universe-polymorphic rearrangement theory for absolutely convergent well-ordered series in normed
and complete normed additive commutative groups: invariance under arbitrary ordinal bijections
across distinct universes, symmetric $\omega$-reordering theorems to and from $\mathbb{N}$ and
$\omega$, Dieudonné's countable-bijection characterization and bijection-independence of sequential
sums, canonical universe-polymorphic equivalences for $\omega \cdot 2$ and $\omega^2$, and the
conditional-convergence sharpness counterexample on $\omega \cdot 2$.

## Main definitions

* `PaperLib.Ordinal.omegaMulTwoEquivNat`: canonical universe-polymorphic bijection
  `Set.Iio (ω * 2) ≃ ℕ` sending $n \mapsto 2n$ and $\omega + n \mapsto 2n + 1$.
* `PaperLib.Ordinal.omegaSqEquivProd`: canonical universe-polymorphic bijection
  `Set.Iio (ω ^ 2) ≃ ℕ × ℕ` sending $\omega \cdot c + r \mapsto (r, c)$.
* `PaperLib.Ordinal.omegaSqEquivNat`: canonical universe-polymorphic bijection
  `Set.Iio (ω ^ 2) ≃ ℕ` via `Nat.pairEquiv`.

## Main results

* General bijection invariance (`α : _root_.Ordinal.{u}`, `β : _root_.Ordinal.{v}`):
  `PaperLib.WellOrderedSeries.absConverges_comp_equiv_iff`,
  `PaperLib.WellOrderedSeries.absConverges_comp_bijective_iff`,
  `PaperLib.WellOrderedSeries.AbsConverges.comp_equiv`,
  `PaperLib.WellOrderedSeries.AbsConverges.comp_bijective`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_norm_comp_equiv_eq`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_norm_comp_bijective_eq`,
  `PaperLib.WellOrderedSeries.AbsConverges.converges_comp_equiv`,
  `PaperLib.WellOrderedSeries.AbsConverges.converges_comp_bijective`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_comp_equiv_eq`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_comp_bijective_eq`.
* Reordering to and from $\mathbb{N}$ / $\omega$:
  `PaperLib.WellOrderedSeries.AbsConverges.comp_bijective_to_nat`,
  `PaperLib.WellOrderedSeries.AbsConverges.converges_comp_bijective_to_nat`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_comp_bijective_to_nat_eq_sum_omegaHyperseq`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_comp_bijective_to_nat_eq_seqTsum`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_comp_bijective_to_nat_eq_tsum`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_norm_comp_bijective_to_nat_eq`,
  `PaperLib.IsSeqAbsSummable.absConverges_comp_bijective_to_nat`,
  `PaperLib.IsSeqAbsSummable.sum_comp_bijective_to_nat_eq_seqTsum`,
  `PaperLib.WellOrderedSeries.AbsConverges.comp_equiv_to_nat`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_comp_equiv_to_nat_eq_sum_omegaHyperseq`,
  `PaperLib.WellOrderedSeries.AbsConverges.comp_bijective_to_omega0`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_comp_bijective_to_omega0_eq_sum_omegaHyperseq`,
  `PaperLib.WellOrderedSeries.AbsConverges.isSeqAbsSummable_comp_bijective_from_nat`,
  `PaperLib.WellOrderedSeries.AbsConverges.omegaHyperseq_comp_bijective_from_nat`,
  `PaperLib.WellOrderedSeries.AbsConverges.summable_norm_comp_bijective_from_nat`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_norm_omegaHyperseq_comp_bijective_from_nat_eq`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_omegaHyperseq_comp_bijective_from_nat_eq`,
  `PaperLib.WellOrderedSeries.AbsConverges.seqTsum_comp_bijective_from_nat_eq`,
  `PaperLib.WellOrderedSeries.AbsConverges.tsum_comp_bijective_from_nat_eq`,
  `PaperLib.WellOrderedSeries.AbsConverges.omegaHyperseq_comp_equiv_from_nat`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_omegaHyperseq_comp_equiv_from_nat_eq`,
  `PaperLib.WellOrderedSeries.AbsConverges.comp_bijective_from_omega0`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_comp_bijective_from_omega0_eq`.
* Dieudonné characterization: `PaperLib.isSeqAbsSummable_comp_iff_of_bijective`,
  `PaperLib.WellOrderedSeries.absConverges_iff_forall_bijective_isSeqAbsSummable`,
  `PaperLib.WellOrderedSeries.absConverges_iff_exists_bijective_isSeqAbsSummable`,
  `PaperLib.seqTsum_comp_eq_of_bijective`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_eq_seqTsum_comp_bijective`.
* Canonical equivalences ($\omega \cdot 2$, $\omega^2$) and sharpness counterexample:
  `PaperLib.Ordinal.natCast_lt_omega0_mul_two`,
  `PaperLib.Ordinal.omega0_add_natCast_lt_omega0_mul_two`,
  `PaperLib.Ordinal.isCountablyInfinite_omega0_mul_two`,
  `PaperLib.Ordinal.omega0_le_omega0_sq`,
  `PaperLib.Ordinal.omega0_mul_add_lt_omega0_sq`,
  `PaperLib.Ordinal.isCountablyInfinite_omega0_sq`,
  `PaperLib.WellOrderedSeries.exists_converges_omegaHyperseq_and_diverges_omegaMulTwo`.

## References

* Georg Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre*, Mathematische Annalen
  (1895), DOI: `10.1007/bf02124929`.
* C. Bessaga and Aleksander Pełczyński, *On bases and unconditional convergence of series in
  Banach spaces*, Studia Mathematica (1958), DOI: `10.4064/sm-17-2-151-164`.
* John Elton, *Extremely weakly unconditionally convergent series*, Israel Journal of
  Mathematics **40** (1981), no. 3–4, 255–258, DOI: `10.1007/bf02761366`.
* Joseph Diestel, *Sequences and Series in Banach Spaces*, Springer (1984),
  DOI: `10.1007/978-1-4612-5200-9`.
* V. Kadets and M. Kadets, *Rearrangements of Series in Banach Spaces*, American Mathematical
  Society (1991), DOI: `10.1090/mmono/086`.
* Mikhail I. Kadets and Vladimir M. Kadets, *Series in Banach Spaces*, Birkhäuser (1996),
  DOI: `10.1007/978-3-0348-9196-7`.
-/

public section

namespace PaperLib

open _root_.Set

private lemma tsum_comp_bijective {ι₁ ι₂ X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    (a : ι₂ → X) {f : ι₁ → ι₂} (hf : Function.Bijective f) :
    (∑' i : ι₁, (a ∘ f) i) = ∑' j : ι₂, a j :=
  (Equiv.ofBijective f hf).tsum_eq a

/-! ### Section 1: General bijection invariance across arbitrary ordinals -/

section GeneralBijectionInvariance

universe u v w

namespace WellOrderedSeries

variable {X : Type w} [NormedAddCommGroup X] {α : _root_.Ordinal.{u}} {β : _root_.Ordinal.{v}}

/-- Reindexing a hypersequence by an equivalence `Set.Iio β ≃ Set.Iio α` preserves absolute
convergence across arbitrary ordinals and universes. -/
theorem absConverges_comp_equiv_iff {a : Iio α → X} (e : Iio β ≃ Iio α) :
    AbsConverges (a ∘ e) ↔ AbsConverges a := by
  rw [absConverges_iff_summable_norm, absConverges_iff_summable_norm]
  exact e.summable_iff (f := fun i : Iio α ↦ ‖a i‖)

/-- Reindexing a hypersequence by a bijection `Set.Iio β → Set.Iio α` preserves absolute
convergence across arbitrary ordinals and universes. -/
theorem absConverges_comp_bijective_iff {a : Iio α → X} {f : Iio β → Iio α}
    (hf : Function.Bijective f) : AbsConverges (a ∘ f) ↔ AbsConverges a :=
  absConverges_comp_equiv_iff (Equiv.ofBijective f hf)

/-- Absolute convergence is preserved under precomposition with an equivalence
`Set.Iio β ≃ Set.Iio α`. -/
theorem AbsConverges.comp_equiv {a : Iio α → X} (ha : AbsConverges a) (e : Iio β ≃ Iio α) :
    AbsConverges (a ∘ e) :=
  (absConverges_comp_equiv_iff e).mpr ha

/-- Absolute convergence is preserved under precomposition with a bijection
`Set.Iio β → Set.Iio α`. -/
theorem AbsConverges.comp_bijective {a : Iio α → X} (ha : AbsConverges a)
    {f : Iio β → Iio α} (hf : Function.Bijective f) : AbsConverges (a ∘ f) :=
  (absConverges_comp_bijective_iff hf).mpr ha

/-- Norm sums of absolutely convergent well-ordered series are invariant under equivalences
`Set.Iio β ≃ Set.Iio α`. -/
theorem AbsConverges.sum_norm_comp_equiv_eq {a : Iio α → X} (ha : AbsConverges a)
    (e : Iio β ≃ Iio α) :
    sum (fun i : Iio β ↦ ‖(a ∘ e) i‖) = sum (fun i : Iio α ↦ ‖a i‖) := by
  rw [sum_norm_eq_tsum_norm (ha.comp_equiv e), sum_norm_eq_tsum_norm ha]
  exact e.tsum_eq fun i : Iio α ↦ ‖a i‖

/-- Norm sums of absolutely convergent well-ordered series are invariant under bijections
`Set.Iio β → Set.Iio α`. -/
theorem AbsConverges.sum_norm_comp_bijective_eq {a : Iio α → X} (ha : AbsConverges a)
    {f : Iio β → Iio α} (hf : Function.Bijective f) :
    sum (fun i : Iio β ↦ ‖(a ∘ f) i‖) = sum (fun i : Iio α ↦ ‖a i‖) :=
  ha.sum_norm_comp_equiv_eq (Equiv.ofBijective f hf)

section Complete

variable [CompleteSpace X]

/-- In a complete normed group, every reindexing by `e : Set.Iio β ≃ Set.Iio α` of an
absolutely convergent well-ordered series converges. -/
theorem AbsConverges.converges_comp_equiv {a : Iio α → X} (ha : AbsConverges a)
    (e : Iio β ≃ Iio α) : Converges (a ∘ e) :=
  (ha.comp_equiv e).converges

/-- In a complete normed group, every bijective reindexing of an absolutely convergent
well-ordered series converges. -/
theorem AbsConverges.converges_comp_bijective {a : Iio α → X} (ha : AbsConverges a)
    {f : Iio β → Iio α} (hf : Function.Bijective f) : Converges (a ∘ f) :=
  (ha.comp_bijective hf).converges

/-- In a complete normed group, sums of absolutely convergent well-ordered series are invariant
under equivalences `Set.Iio β ≃ Set.Iio α`. -/
theorem AbsConverges.sum_comp_equiv_eq {a : Iio α → X} (ha : AbsConverges a)
    (e : Iio β ≃ Iio α) : sum (a ∘ e) = sum a := by
  rw [(ha.comp_equiv e).sum_eq_tsum, ha.sum_eq_tsum]
  exact e.tsum_eq a

/-- In a complete normed group, sums of absolutely convergent well-ordered series are invariant
under bijections `Set.Iio β → Set.Iio α`. -/
theorem AbsConverges.sum_comp_bijective_eq {a : Iio α → X} (ha : AbsConverges a)
    {f : Iio β → Iio α} (hf : Function.Bijective f) : sum (a ∘ f) = sum a :=
  ha.sum_comp_equiv_eq (Equiv.ofBijective f hf)

end Complete

end WellOrderedSeries

end GeneralBijectionInvariance

/-! ### Section 2: Reordering to and from `ℕ` and `ω` -/

section OmegaRearrangement

universe u v w

section ToNatAndOmega

variable {X : Type v} [NormedAddCommGroup X]

/-- Rearranging a sequentially absolutely summable `a : ℕ → X` along a bijection
`Set.Iio α → ℕ` yields an absolutely convergent well-ordered series over `α`. -/
theorem IsSeqAbsSummable.absConverges_comp_bijective_to_nat {a : ℕ → X}
    (ha : IsSeqAbsSummable a) {α : _root_.Ordinal.{u}} {f : Iio α → ℕ}
    (hf : Function.Bijective f) : WellOrderedSeries.AbsConverges (a ∘ f) := by
  rw [WellOrderedSeries.absConverges_iff_summable_norm]
  exact ((Equiv.ofBijective f hf).summable_iff (f := fun n : ℕ ↦ ‖a n‖)).mpr
    ((isSeqAbsSummable_iff_summable_norm a).mp ha)

/-- In a complete normed group, rearranging a sequentially absolutely summable `a : ℕ → X` along
a bijection `Set.Iio α → ℕ` has well-ordered sum equal to `seqTsum a`. -/
theorem IsSeqAbsSummable.sum_comp_bijective_to_nat_eq_seqTsum [CompleteSpace X]
    {a : ℕ → X} (ha : IsSeqAbsSummable a) {α : _root_.Ordinal.{u}} {f : Iio α → ℕ}
    (hf : Function.Bijective f) : WellOrderedSeries.sum (a ∘ f) = seqTsum a := by
  rw [(ha.absConverges_comp_bijective_to_nat hf).sum_eq_tsum,
    tsum_comp_bijective a hf, ha.seqTsum_eq_tsum]

namespace WellOrderedSeries

/-- If `omegaHyperseq a` absolutely converges over `ω`, then any bijective reordering `a ∘ f`
over `α` absolutely converges. -/
theorem AbsConverges.comp_bijective_to_nat {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{w, v} a)) {α : _root_.Ordinal.{u}} {f : Iio α → ℕ}
    (hf : Function.Bijective f) : AbsConverges (a ∘ f) :=
  (absConverges_omegaHyperseq_iff.mp ha).absConverges_comp_bijective_to_nat hf

/-- If `omegaHyperseq a` absolutely converges over `ω`, then any reordering of `a` by an
equivalence `Set.Iio α ≃ ℕ` absolutely converges. -/
theorem AbsConverges.comp_equiv_to_nat {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{w, v} a)) {α : _root_.Ordinal.{u}} (e : Iio α ≃ ℕ) :
    AbsConverges (a ∘ e) :=
  ha.comp_bijective_to_nat e.bijective

/-- For an absolutely convergent `omegaHyperseq a`, the norm sum over `α` along a bijection
`Set.Iio α → ℕ` equals the norm sum of `omegaHyperseq a`. -/
theorem AbsConverges.sum_norm_comp_bijective_to_nat_eq {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{w, v} a)) {α : _root_.Ordinal.{u}} {f : Iio α → ℕ}
    (hf : Function.Bijective f) :
    sum (fun i : Iio α ↦ ‖(a ∘ f) i‖) =
      sum (fun i : Iio (_root_.Ordinal.omega0 : _root_.Ordinal.{w}) ↦
        ‖omegaHyperseq.{w, v} a i‖) := by
  have htsum : (∑' i : Iio α, ‖(a ∘ f) i‖) = ∑' n : ℕ, ‖a n‖ :=
    tsum_comp_bijective (fun n ↦ ‖a n‖) hf
  rw [sum_norm_eq_tsum_norm (ha.comp_bijective_to_nat hf), htsum,
    ← sum_norm_omegaHyperseq_eq_tsum (absConverges_omegaHyperseq_iff_summable_norm.mp ha)]

/-- For an absolutely convergent `omegaHyperseq a`, reindexing by a bijection
`Set.Iio α → Set.Iio ω` preserves absolute convergence. -/
theorem AbsConverges.comp_bijective_to_omega0 {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{w, v} a)) {α : _root_.Ordinal.{u}}
    {f : Iio α → Iio (_root_.Ordinal.omega0 : _root_.Ordinal.{w})} (hf : Function.Bijective f) :
    AbsConverges (omegaHyperseq.{w, v} a ∘ f) :=
  ha.comp_bijective hf

section Complete

variable [CompleteSpace X]

/-- In a complete normed group, if `omegaHyperseq a` absolutely converges, then any bijective
reordering `a ∘ f` over `α` converges. -/
theorem AbsConverges.converges_comp_bijective_to_nat {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{w, v} a)) {α : _root_.Ordinal.{u}} {f : Iio α → ℕ}
    (hf : Function.Bijective f) : Converges (a ∘ f) :=
  (ha.comp_bijective_to_nat hf).converges

/-- In a complete normed group, if `omegaHyperseq a` absolutely converges, then
`sum (a ∘ f) = seqTsum a` for any bijection `f : Set.Iio α → ℕ`. -/
theorem AbsConverges.sum_comp_bijective_to_nat_eq_seqTsum {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{w, v} a)) {α : _root_.Ordinal.{u}} {f : Iio α → ℕ}
    (hf : Function.Bijective f) : sum (a ∘ f) = seqTsum a :=
  (absConverges_omegaHyperseq_iff.mp ha).sum_comp_bijective_to_nat_eq_seqTsum hf

/-- In a complete normed group, if `omegaHyperseq a` absolutely converges, then
`sum (a ∘ f) = ∑' n, a n` for any bijection `f : Set.Iio α → ℕ`. -/
theorem AbsConverges.sum_comp_bijective_to_nat_eq_tsum {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{w, v} a)) {α : _root_.Ordinal.{u}} {f : Iio α → ℕ}
    (hf : Function.Bijective f) : sum (a ∘ f) = ∑' n : ℕ, a n :=
  (ha.sum_comp_bijective_to_nat_eq_seqTsum hf).trans
    (absConverges_omegaHyperseq_iff.mp ha).seqTsum_eq_tsum

/-- In a complete normed group, if `omegaHyperseq a` absolutely converges, then
`sum (a ∘ f) = sum (omegaHyperseq a)` for any bijection `f : Set.Iio α → ℕ`. -/
theorem AbsConverges.sum_comp_bijective_to_nat_eq_sum_omegaHyperseq {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{w, v} a)) {α : _root_.Ordinal.{u}} {f : Iio α → ℕ}
    (hf : Function.Bijective f) : sum (a ∘ f) = sum (omegaHyperseq.{w, v} a) := by
  have ha_seq := absConverges_omegaHyperseq_iff.mp ha
  rw [ha.sum_comp_bijective_to_nat_eq_seqTsum hf,
    sum_omegaHyperseq_eq_seqTsum ha_seq.isSeqSummable]

/-- In a complete normed group, if `omegaHyperseq a` absolutely converges, then
`sum (a ∘ e) = sum (omegaHyperseq a)` for any equivalence `e : Set.Iio α ≃ ℕ`. -/
theorem AbsConverges.sum_comp_equiv_to_nat_eq_sum_omegaHyperseq {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{w, v} a)) {α : _root_.Ordinal.{u}} (e : Iio α ≃ ℕ) :
    sum (a ∘ e) = sum (omegaHyperseq.{w, v} a) :=
  ha.sum_comp_bijective_to_nat_eq_sum_omegaHyperseq e.bijective

/-- In a complete normed group, if `omegaHyperseq a` absolutely converges, then
`sum (omegaHyperseq a ∘ f) = sum (omegaHyperseq a)` for any bijection `Set.Iio α → Set.Iio ω`.
-/
theorem AbsConverges.sum_comp_bijective_to_omega0_eq_sum_omegaHyperseq {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{w, v} a)) {α : _root_.Ordinal.{u}}
    {f : Iio α → Iio (_root_.Ordinal.omega0 : _root_.Ordinal.{w})} (hf : Function.Bijective f) :
    sum (omegaHyperseq.{w, v} a ∘ f) = sum (omegaHyperseq.{w, v} a) :=
  ha.sum_comp_bijective_eq hf

end Complete

end WellOrderedSeries

end ToNatAndOmega

section FromNatAndOmega

variable {X : Type v} [NormedAddCommGroup X]

namespace WellOrderedSeries

/-- Pulling back an absolutely convergent well-ordered series `a : Set.Iio α → X` along a
bijection `f : ℕ → Set.Iio α` yields a sequentially absolutely summable sequence. -/
theorem AbsConverges.isSeqAbsSummable_comp_bijective_from_nat {α : _root_.Ordinal.{u}}
    {a : Iio α → X} (ha : AbsConverges a) {f : ℕ → Iio α} (hf : Function.Bijective f) :
    IsSeqAbsSummable (a ∘ f) := by
  rw [isSeqAbsSummable_iff_summable_norm]
  exact ((Equiv.ofBijective f hf).summable_iff (f := fun i : Iio α ↦ ‖a i‖)).mpr
    ((absConverges_iff_summable_norm a).mp ha)

/-- Pulling back an absolutely convergent well-ordered series `a : Set.Iio α → X` along a
bijection `f : ℕ → Set.Iio α` yields an absolutely convergent `omegaHyperseq`. -/
theorem AbsConverges.omegaHyperseq_comp_bijective_from_nat {α : _root_.Ordinal.{u}} {a : Iio α → X}
    (ha : AbsConverges a) {f : ℕ → Iio α} (hf : Function.Bijective f) :
    AbsConverges (omegaHyperseq.{w, v} (a ∘ f)) :=
  absConverges_omegaHyperseq_iff.mpr (ha.isSeqAbsSummable_comp_bijective_from_nat hf)

/-- Pulling back an absolutely convergent well-ordered series along an equivalence
`e : ℕ ≃ Set.Iio α` yields an absolutely convergent `omegaHyperseq`. -/
theorem AbsConverges.omegaHyperseq_comp_equiv_from_nat {α : _root_.Ordinal.{u}} {a : Iio α → X}
    (ha : AbsConverges a) (e : ℕ ≃ Iio α) : AbsConverges (omegaHyperseq.{w, v} (a ∘ e)) :=
  ha.omegaHyperseq_comp_bijective_from_nat e.bijective

/-- Pulling back an absolutely convergent well-ordered series `a : Set.Iio α → X` along a
bijection `f : ℕ → Set.Iio α` makes `n ↦ ‖(a ∘ f) n‖` unconditionally summable. -/
theorem AbsConverges.summable_norm_comp_bijective_from_nat {α : _root_.Ordinal.{u}} {a : Iio α → X}
    (ha : AbsConverges a) {f : ℕ → Iio α} (hf : Function.Bijective f) :
    _root_.Summable fun n : ℕ ↦ ‖(a ∘ f) n‖ :=
  (isSeqAbsSummable_iff_summable_norm _).mp (ha.isSeqAbsSummable_comp_bijective_from_nat hf)

/-- The norm sum of `omegaHyperseq (a ∘ f)` over `ω` equals the norm sum of `a` over `α`
for any bijection `f : ℕ → Set.Iio α`. -/
theorem AbsConverges.sum_norm_omegaHyperseq_comp_bijective_from_nat_eq {α : _root_.Ordinal.{u}}
    {a : Iio α → X} (ha : AbsConverges a) {f : ℕ → Iio α} (hf : Function.Bijective f) :
    sum (fun β : Iio (_root_.Ordinal.omega0 : _root_.Ordinal.{w}) ↦
        ‖omegaHyperseq.{w, v} (a ∘ f) β‖) =
      sum (fun γ : Iio α ↦ ‖a γ‖) := by
  rw [sum_norm_omegaHyperseq_eq_tsum (ha.summable_norm_comp_bijective_from_nat hf),
    sum_norm_eq_tsum_norm ha]
  exact tsum_comp_bijective (fun γ : Iio α ↦ ‖a γ‖) hf

/-- Pulling back an absolutely convergent well-ordered series `a : Set.Iio α → X` along a
bijection `Set.Iio ω → Set.Iio α` preserves absolute convergence. -/
theorem AbsConverges.comp_bijective_from_omega0 {α : _root_.Ordinal.{u}} {a : Iio α → X}
    (ha : AbsConverges a) {f : Iio (_root_.Ordinal.omega0 : _root_.Ordinal.{w}) → Iio α}
    (hf : Function.Bijective f) : AbsConverges (a ∘ f) :=
  ha.comp_bijective hf

section Complete

variable [CompleteSpace X]

/-- In a complete normed group, for an absolutely convergent `a : Set.Iio α → X` and bijection
`f : ℕ → Set.Iio α`, `seqTsum (a ∘ f) = sum a`. -/
theorem AbsConverges.seqTsum_comp_bijective_from_nat_eq {α : _root_.Ordinal.{u}} {a : Iio α → X}
    (ha : AbsConverges a) {f : ℕ → Iio α} (hf : Function.Bijective f) :
    seqTsum (a ∘ f) = sum a := by
  rw [(ha.isSeqAbsSummable_comp_bijective_from_nat hf).seqTsum_eq_tsum,
    tsum_comp_bijective a hf, ha.sum_eq_tsum]

/-- In a complete normed group, for an absolutely convergent `a : Set.Iio α → X` and bijection
`f : ℕ → Set.Iio α`, `∑' n, (a ∘ f) n = sum a`. -/
theorem AbsConverges.tsum_comp_bijective_from_nat_eq {α : _root_.Ordinal.{u}} {a : Iio α → X}
    (ha : AbsConverges a) {f : ℕ → Iio α} (hf : Function.Bijective f) :
    (∑' n : ℕ, (a ∘ f) n) = sum a := by
  rw [tsum_comp_bijective a hf, ha.sum_eq_tsum]

/-- In a complete normed group, for an absolutely convergent `a : Set.Iio α → X` and bijection
`f : ℕ → Set.Iio α`, `sum (omegaHyperseq (a ∘ f)) = sum a`. -/
theorem AbsConverges.sum_omegaHyperseq_comp_bijective_from_nat_eq {α : _root_.Ordinal.{u}}
    {a : Iio α → X} (ha : AbsConverges a) {f : ℕ → Iio α} (hf : Function.Bijective f) :
    sum (omegaHyperseq.{w, v} (a ∘ f)) = sum a := by
  rw [sum_omegaHyperseq_eq_seqTsum
      (ha.isSeqAbsSummable_comp_bijective_from_nat hf).isSeqSummable,
    ha.seqTsum_comp_bijective_from_nat_eq hf]

/-- In a complete normed group, for an absolutely convergent `a : Set.Iio α → X` and equivalence
`e : ℕ ≃ Set.Iio α`, `sum (omegaHyperseq (a ∘ e)) = sum a`. -/
theorem AbsConverges.sum_omegaHyperseq_comp_equiv_from_nat_eq {α : _root_.Ordinal.{u}}
    {a : Iio α → X} (ha : AbsConverges a) (e : ℕ ≃ Iio α) :
    sum (omegaHyperseq.{w, v} (a ∘ e)) = sum a :=
  ha.sum_omegaHyperseq_comp_bijective_from_nat_eq e.bijective

/-- In a complete normed group, for an absolutely convergent `a : Set.Iio α → X` and bijection
`f : Set.Iio ω → Set.Iio α`, `sum (a ∘ f) = sum a`. -/
theorem AbsConverges.sum_comp_bijective_from_omega0_eq {α : _root_.Ordinal.{u}} {a : Iio α → X}
    (ha : AbsConverges a) {f : Iio (_root_.Ordinal.omega0 : _root_.Ordinal.{w}) → Iio α}
    (hf : Function.Bijective f) : sum (a ∘ f) = sum a :=
  ha.sum_comp_bijective_eq hf

end Complete

end WellOrderedSeries

end FromNatAndOmega

end OmegaRearrangement

/-! ### Section 3: Dieudonné characterization and bijection-independence -/

section DieudonneCharacterization

universe u v

/-- Sequential absolute summability of `a ∘ f` is invariant across all bijections
`f : ℕ → Set.Iio α`. -/
theorem isSeqAbsSummable_comp_iff_of_bijective {X : Type v} [SeminormedAddCommGroup X]
    {α : _root_.Ordinal.{u}} (a : Iio α → X) {f g : ℕ → Iio α} (hf : Function.Bijective f)
    (hg : Function.Bijective g) : IsSeqAbsSummable (a ∘ f) ↔ IsSeqAbsSummable (a ∘ g) := by
  rw [isSeqAbsSummable_iff_summable_norm, isSeqAbsSummable_iff_summable_norm]
  exact ((Equiv.ofBijective f hf).summable_iff (f := fun i : Iio α ↦ ‖a i‖)).trans
    ((Equiv.ofBijective g hg).summable_iff (f := fun i : Iio α ↦ ‖a i‖)).symm

/-- For a countably infinite ordinal `α`, a well-ordered series `a : Set.Iio α → X` absolutely
converges iff `a ∘ f` is sequentially absolutely summable for every bijection
`f : ℕ → Set.Iio α`. -/
theorem WellOrderedSeries.absConverges_iff_forall_bijective_isSeqAbsSummable {X : Type v}
    [NormedAddCommGroup X] {α : _root_.Ordinal.{u}} (hα : Ordinal.IsCountablyInfinite α)
    (a : Iio α → X) :
    WellOrderedSeries.AbsConverges a ↔
      ∀ f : ℕ → Iio α, Function.Bijective f → IsSeqAbsSummable (a ∘ f) := by
  refine ⟨fun ha _ hf ↦ ha.isSeqAbsSummable_comp_bijective_from_nat hf, fun hall ↦ ?_⟩
  obtain ⟨e⟩ := hα.nonempty_equiv_nat
  have hsymm := hall e.symm e.symm.bijective
  rw [WellOrderedSeries.absConverges_iff_summable_norm]
  exact (e.symm.summable_iff (f := fun i : Iio α ↦ ‖a i‖)).mp
    ((isSeqAbsSummable_iff_summable_norm _).mp hsymm)

/-- For a countably infinite ordinal `α`, a well-ordered series `a : Set.Iio α → X` absolutely
converges iff there exists a bijection `f : ℕ → Set.Iio α` with `a ∘ f` sequentially
absolutely summable. -/
theorem WellOrderedSeries.absConverges_iff_exists_bijective_isSeqAbsSummable {X : Type v}
    [NormedAddCommGroup X] {α : _root_.Ordinal.{u}} (hα : Ordinal.IsCountablyInfinite α)
    (a : Iio α → X) :
    WellOrderedSeries.AbsConverges a ↔
      ∃ f : ℕ → Iio α, Function.Bijective f ∧ IsSeqAbsSummable (a ∘ f) := by
  refine ⟨fun ha ↦ ?_, fun ⟨f, hf, haf⟩ ↦ ?_⟩
  · obtain ⟨e⟩ := hα.nonempty_equiv_nat
    exact ⟨e.symm, e.symm.bijective,
      ha.isSeqAbsSummable_comp_bijective_from_nat e.symm.bijective⟩
  · rw [WellOrderedSeries.absConverges_iff_summable_norm]
    exact ((Equiv.ofBijective f hf).summable_iff (f := fun i : Iio α ↦ ‖a i‖)).mp
      ((isSeqAbsSummable_iff_summable_norm _).mp haf)

/-- In a complete normed group, if `a ∘ f` is sequentially absolutely summable for one bijection
`f : ℕ → Set.Iio α`, then `seqTsum (a ∘ f) = seqTsum (a ∘ g)` for every bijection
`g : ℕ → Set.Iio α`. -/
theorem seqTsum_comp_eq_of_bijective {X : Type v} [NormedAddCommGroup X] [CompleteSpace X]
    {α : _root_.Ordinal.{u}} {a : Iio α → X} {f g : ℕ → Iio α} (hf : Function.Bijective f)
    (hg : Function.Bijective g) (haf : IsSeqAbsSummable (a ∘ f)) :
    seqTsum (a ∘ f) = seqTsum (a ∘ g) := by
  have hag : IsSeqAbsSummable (a ∘ g) := (isSeqAbsSummable_comp_iff_of_bijective a hf hg).mp haf
  rw [haf.seqTsum_eq_tsum, hag.seqTsum_eq_tsum, tsum_comp_bijective a hf,
    tsum_comp_bijective a hg]

/-- In a complete normed group, the sum of an absolutely convergent well-ordered series
`a : Set.Iio α → X` equals `seqTsum (a ∘ f)` for any bijection `f : ℕ → Set.Iio α`. -/
theorem WellOrderedSeries.AbsConverges.sum_eq_seqTsum_comp_bijective {X : Type v}
    [NormedAddCommGroup X] [CompleteSpace X] {α : _root_.Ordinal.{u}} {a : Iio α → X}
    (ha : WellOrderedSeries.AbsConverges a) {f : ℕ → Iio α} (hf : Function.Bijective f) :
    WellOrderedSeries.sum a = seqTsum (a ∘ f) :=
  (ha.seqTsum_comp_bijective_from_nat_eq hf).symm

end DieudonneCharacterization

/-! ### Section 4: Canonical equivalences (`ω · 2`, `ω ^ 2`) and conditional sharpness -/

section CanonicalEquivalencesAndSharpness

universe u

namespace Ordinal

open _root_.Ordinal

/-- Every natural number cast into `_root_.Ordinal.{u}` lies strictly below `ω * 2`. -/
theorem natCast_lt_omega0_mul_two (n : ℕ) :
    (n : _root_.Ordinal.{u}) < omega0.{u} * 2 :=
  (natCast_lt_omega0 n).trans_le (le_mul_left _ zero_lt_two)

/-- Every ordinal of the form `ω + n` lies strictly below `ω * 2`. -/
theorem omega0_add_natCast_lt_omega0_mul_two (n : ℕ) :
    omega0.{u} + (n : _root_.Ordinal.{u}) < omega0.{u} * 2 := by
  rw [_root_.Ordinal.mul_two]
  exact (add_lt_add_iff_left omega0.{u}).mpr (natCast_lt_omega0 n)

/-- Canonical universe-polymorphic bijection `Set.Iio (ω * 2) ≃ ℕ` sending `n ↦ 2 * n` and
`ω + n ↦ 2 * n + 1`. -/
noncomputable def omegaMulTwoEquivNat : Iio (omega0.{u} * 2) ≃ ℕ where
  toFun x :=
    if hx : x.1 < omega0.{u} then 2 * omegaIioOrderIso.{u} ⟨x.1, hx⟩
    else
      have hxsub : x.1 - omega0.{u} < omega0.{u} := by
        rw [_root_.Ordinal.sub_lt_of_le (not_lt.mp hx), ← _root_.Ordinal.mul_two]
        exact x.2
      2 * omegaIioOrderIso.{u} ⟨x.1 - omega0.{u}, hxsub⟩ + 1
  invFun k :=
    if k % 2 = 0 then ⟨(k / 2 : ℕ), natCast_lt_omega0_mul_two (k / 2)⟩
    else ⟨omega0.{u} + (k / 2 : ℕ), omega0_add_natCast_lt_omega0_mul_two (k / 2)⟩
  left_inv x := by
    ext
    dsimp only
    by_cases hx : x.1 < omega0.{u}
    · simp only [hx, ↓reduceDIte]
      have hmod : (2 * omegaIioOrderIso.{u} ⟨x.1, hx⟩) % 2 = 0 := Nat.mul_mod_right 2 _
      have hdiv : (2 * omegaIioOrderIso.{u} ⟨x.1, hx⟩) / 2 =
          omegaIioOrderIso.{u} ⟨x.1, hx⟩ := Nat.mul_div_right _ zero_lt_two
      simp only [hmod, ↓reduceIte, hdiv, natCast_omegaIioOrderIso]
    · simp only [hx, ↓reduceDIte]
      have hxsub : x.1 - omega0.{u} < omega0.{u} := by
        rw [_root_.Ordinal.sub_lt_of_le (not_lt.mp hx), ← _root_.Ordinal.mul_two]
        exact x.2
      have hmod : (2 * omegaIioOrderIso.{u} ⟨x.1 - omega0.{u}, hxsub⟩ + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * omegaIioOrderIso.{u} ⟨x.1 - omega0.{u}, hxsub⟩ + 1) / 2 =
          omegaIioOrderIso.{u} ⟨x.1 - omega0.{u}, hxsub⟩ := by omega
      simp only [hmod, ↓reduceIte, hdiv, natCast_omegaIioOrderIso,
        _root_.Ordinal.add_sub_cancel_of_le (not_lt.mp hx)]
  right_inv k := by
    dsimp only
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte, natCast_lt_omega0 (k / 2), ↓reduceDIte,
        omegaIioOrderIso_natCast]
      omega
    · have hnotlt : ¬ omega0.{u} + ((k / 2 : ℕ) : _root_.Ordinal.{u}) < omega0.{u} :=
        not_lt_of_ge le_self_add
      simp only [hk, ↓reduceIte, hnotlt, ↓reduceDIte, add_sub_cancel, omegaIioOrderIso_natCast]
      omega

@[simp]
lemma omegaMulTwoEquivNat_apply_nat (n : ℕ) :
    omegaMulTwoEquivNat.{u} ⟨n, natCast_lt_omega0_mul_two n⟩ = 2 * n := by
  dsimp [omegaMulTwoEquivNat]
  rw [dite_eq_left (natCast_lt_omega0 n), omegaIioOrderIso_natCast]

@[simp]
lemma omegaMulTwoEquivNat_apply_omega0_add_nat (n : ℕ) :
    omegaMulTwoEquivNat.{u} ⟨omega0.{u} + n, omega0_add_natCast_lt_omega0_mul_two n⟩ =
      2 * n + 1 := by
  have hnot : ¬ omega0.{u} + (n : _root_.Ordinal.{u}) < omega0.{u} := not_lt_of_ge le_self_add
  dsimp [omegaMulTwoEquivNat]
  simp only [hnot, ↓reduceDIte, add_sub_cancel, omegaIioOrderIso_natCast]

@[simp]
lemma omegaMulTwoEquivNat_symm_apply_even (n : ℕ) :
    omegaMulTwoEquivNat.{u}.symm (2 * n) = ⟨n, natCast_lt_omega0_mul_two n⟩ :=
  omegaMulTwoEquivNat.symm_apply_eq.mpr (omegaMulTwoEquivNat_apply_nat n).symm

@[simp]
lemma omegaMulTwoEquivNat_symm_apply_odd (n : ℕ) :
    omegaMulTwoEquivNat.{u}.symm (2 * n + 1) =
      ⟨omega0.{u} + n, omega0_add_natCast_lt_omega0_mul_two n⟩ :=
  omegaMulTwoEquivNat.symm_apply_eq.mpr (omegaMulTwoEquivNat_apply_omega0_add_nat n).symm

/-- `ω * 2` is countably infinite in every universe. -/
theorem isCountablyInfinite_omega0_mul_two : IsCountablyInfinite (omega0.{u} * 2) :=
  IsCountablyInfinite.of_bijective_nat omegaMulTwoEquivNat omegaMulTwoEquivNat.bijective

/-- `ω ≤ ω ^ 2` in every universe. -/
theorem omega0_le_omega0_sq : omega0.{u} ≤ omega0.{u} ^ 2 := by
  rw [pow_two]
  exact le_mul_left _ omega0_pos

/-- Every ordinal `ω * c + r` with `c, r : ℕ` lies strictly below `ω ^ 2`. -/
theorem omega0_mul_add_lt_omega0_sq (c r : ℕ) :
    omega0.{u} * c + r < omega0.{u} ^ 2 := by
  rw [pow_two]
  exact lt_mul_iff.mpr ⟨c, natCast_lt_omega0 c, r, natCast_lt_omega0 r, rfl⟩

/-- Canonical universe-polymorphic bijection `Set.Iio (ω ^ 2) ≃ ℕ × ℕ` sending
`ω * c + r ↦ (r, c)`. -/
noncomputable def omegaSqEquivProd : Iio (omega0.{u} ^ 2) ≃ ℕ × ℕ where
  toFun x :=
    (omegaIioOrderIso.{u} ⟨x.1 % omega0.{u}, mod_lt x.1 omega0_ne_zero⟩,
      omegaIioOrderIso.{u} ⟨x.1 / omega0.{u},
        (lt_mul_iff_div_lt omega0_ne_zero).mp (pow_two omega0.{u} ▸ x.2)⟩)
  invFun p := ⟨omega0.{u} * p.2 + p.1, omega0_mul_add_lt_omega0_sq p.2 p.1⟩
  left_inv x := by
    ext
    dsimp
    simp only [natCast_omegaIioOrderIso, div_add_mod]
  right_inv p := by
    rcases p with ⟨r, c⟩
    dsimp
    have hdiv : (omega0.{u} * c + r) / omega0.{u} = c := by
      rw [mul_add_div _ omega0_ne_zero, div_eq_zero_of_lt (natCast_lt_omega0 r), add_zero]
    simp only [mul_add_mod_self, natCast_mod_omega0, omegaIioOrderIso_natCast, hdiv]

@[simp]
lemma omegaSqEquivProd_symm_apply_coe (p : ℕ × ℕ) :
    ((omegaSqEquivProd.{u}.symm p : Iio (omega0.{u} ^ 2)) : _root_.Ordinal.{u}) =
      omega0.{u} * p.2 + p.1 := by
  rfl

@[simp]
lemma omegaSqEquivProd_apply_omega0_mul_add (c r : ℕ) :
    omegaSqEquivProd.{u} ⟨omega0.{u} * c + r, omega0_mul_add_lt_omega0_sq c r⟩ = (r, c) :=
  omegaSqEquivProd.apply_symm_apply (r, c)

@[simp]
lemma omegaSqEquivProd_apply_nat (r : ℕ) :
    omegaSqEquivProd.{u} ⟨r, (natCast_lt_omega0 r).trans_le omega0_le_omega0_sq⟩ = (r, 0) := by
  have h := omegaSqEquivProd_apply_omega0_mul_add.{u} 0 r
  simpa only [Nat.cast_zero, mul_zero, zero_add] using h

/-- Canonical universe-polymorphic bijection `Set.Iio (ω ^ 2) ≃ ℕ` via `Nat.pairEquiv`. -/
noncomputable def omegaSqEquivNat : Iio (omega0.{u} ^ 2) ≃ ℕ :=
  omegaSqEquivProd.{u}.trans Nat.pairEquiv

lemma omegaSqEquivNat_def :
    omegaSqEquivNat.{u} = omegaSqEquivProd.{u}.trans Nat.pairEquiv := by rfl

@[simp]
lemma omegaSqEquivNat_apply_omega0_mul_add (c r : ℕ) :
    omegaSqEquivNat.{u} ⟨omega0.{u} * c + r, omega0_mul_add_lt_omega0_sq c r⟩ =
      Nat.pair r c := by
  rw [omegaSqEquivNat_def]
  exact congrArg Nat.pairEquiv (omegaSqEquivProd_apply_omega0_mul_add c r)

@[simp]
lemma omegaSqEquivNat_apply_nat (r : ℕ) :
    omegaSqEquivNat.{u} ⟨r, (natCast_lt_omega0 r).trans_le omega0_le_omega0_sq⟩ =
      Nat.pair r 0 := by
  rw [omegaSqEquivNat_def]
  exact congrArg Nat.pairEquiv (omegaSqEquivProd_apply_nat r)

@[simp]
lemma omegaSqEquivNat_symm_apply_pair (r c : ℕ) :
    omegaSqEquivNat.{u}.symm (Nat.pair r c) =
      ⟨omega0.{u} * c + r, omega0_mul_add_lt_omega0_sq c r⟩ :=
  omegaSqEquivNat.symm_apply_eq.mpr (omegaSqEquivNat_apply_omega0_mul_add c r).symm

/-- `ω ^ 2` is countably infinite in every universe. -/
theorem isCountablyInfinite_omega0_sq : IsCountablyInfinite (omega0.{u} ^ 2) :=
  IsCountablyInfinite.of_bijective_nat omegaSqEquivNat omegaSqEquivNat.bijective

end Ordinal

namespace WellOrderedSeries

/-- Sharpness counterexample for conditional convergence: the paired alternating harmonic series
`a` converges over `ω`, fails to absolutely converge over `ω`, and its rearrangement along
`Ordinal.omegaMulTwoEquivNat : Set.Iio (ω * 2) ≃ ℕ` diverges over `ω * 2`. -/
theorem exists_converges_omegaHyperseq_and_diverges_omegaMulTwo :
    ∃ a : ℕ → ℝ,
      Converges (omegaHyperseq.{u, 0} a) ∧
        ¬ AbsConverges (omegaHyperseq.{u, 0} a) ∧
          Diverges (a ∘ Ordinal.omegaMulTwoEquivNat.{u}) := by
  let a : ℕ → ℝ := fun n ↦
    if Even n then (1 : ℝ) / ((n / 2 : ℕ) + 1) else -((1 : ℝ) / ((n / 2 : ℕ) + 1))
  have ha_even : ∀ k : ℕ, seqPartialSum a (2 * k) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, seqPartialSum_succ, seqPartialSum_succ, ih]
      simp [a, even_two_mul k, show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  have ha_odd : ∀ k : ℕ, seqPartialSum a (2 * k + 1) = (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    rw [seqPartialSum_succ, ha_even k, zero_add]
    simp [a, even_two_mul k, show (2 * k) / 2 = k by omega]
  have hle_bound : ∀ n : ℕ,
      0 ≤ seqPartialSum a n ∧ seqPartialSum a n ≤ (1 : ℝ) / ((n / 2 : ℕ) + 1) := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [ha_even k]; exact ⟨le_rfl, by positivity⟩
    · rw [ha_odd k, show (2 * k + 1) / 2 = k by omega]; exact ⟨by positivity, le_rfl⟩
  have hdiv_tend : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hconv_seq : HasSeqSum a 0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hdiv_tend)
    (fun n ↦ (hle_bound n).1) (fun n ↦ (hle_bound n).2)
  have ha_two_mul : ∀ k : ℕ, a (2 * k) = (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    simp [a, even_two_mul k, show (2 * k) / 2 = k by omega]
  have hnot_harm : ¬ _root_.Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) := fun h ↦
    Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) 1).mp (by
        simpa only [Nat.cast_add, Nat.cast_one] using h))
  refine ⟨a, WellOrderedSeries.HasSeqSum.converges_omegaHyperseq hconv_seq, fun habs ↦ ?_, ?_⟩
  · have heven := (absConverges_omegaHyperseq_iff.mp habs).even
    rw [isSeqAbsSummable_iff_summable_norm] at heven
    have hnorm_eq :
        (fun k : ℕ ↦ ‖a (2 * k)‖) = fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) := by
      funext k
      rw [ha_two_mul k, Real.norm_of_nonneg (by positivity)]
    exact hnot_harm (hnorm_eq ▸ heven)
  · rw [diverges_iff_not_converges]
    intro hconv_rearr
    let b : Iio (_root_.Ordinal.omega0.{u} * 2) → ℝ := a ∘ Ordinal.omegaMulTwoEquivNat.{u}
    have hle : _root_.Ordinal.omega0.{u} ≤ _root_.Ordinal.omega0.{u} * 2 :=
      _root_.Ordinal.le_mul_left _ zero_lt_two
    have hrest_eq : restrictHyperseq b hle = omegaHyperseq.{u, 0} fun k : ℕ ↦ a (2 * k) := by
      funext α
      have hα_coe : ((Ordinal.omegaIioOrderIso.{u} α : ℕ) : _root_.Ordinal.{u}) = α.1 :=
        Ordinal.natCast_omegaIioOrderIso.{u} α
      have hsub :
          (⟨α.1, α.2.trans_le hle⟩ : Iio (_root_.Ordinal.omega0.{u} * 2)) =
            ⟨(Ordinal.omegaIioOrderIso.{u} α : ℕ),
              Ordinal.natCast_lt_omega0_mul_two (Ordinal.omegaIioOrderIso.{u} α)⟩ :=
        Subtype.ext hα_coe.symm
      rw [restrictHyperseq_apply, omegaHyperseq_apply]
      dsimp [b]
      rw [hsub, Ordinal.omegaMulTwoEquivNat_apply_nat]
    have hconv_rest : Converges (omegaHyperseq.{u, 0} fun k : ℕ ↦ a (2 * k)) :=
      hrest_eq ▸ hconv_rearr.restrictHyperseq hle
    have hsum_even := (converges_omegaHyperseq_iff.mp hconv_rest)
    have hnonneg : ∀ k : ℕ, 0 ≤ a (2 * k) := fun k ↦ by rw [ha_two_mul k]; positivity
    rw [isSeqSummable_iff_summable_of_nonneg hnonneg] at hsum_even
    exact hnot_harm ((funext ha_two_mul) ▸ hsum_even)

end WellOrderedSeries

end CanonicalEquivalencesAndSharpness

end PaperLib
