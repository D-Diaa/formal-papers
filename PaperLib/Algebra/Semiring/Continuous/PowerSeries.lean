module

public import PaperLib.Algebra.Semiring.Continuous.OmegaContinuous
public import Mathlib.Algebra.RingQuot
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Basic.Denumerable

/-!
# ω-Continuous and Dual-Indeterminate Multivariate Power Series

Develops the `ω`-continuous semiring structure on multivariate formal power series
(`MvPowerSeries`), `ω`-continuous evaluation (`PaperLib.MvPowerSeries.evalSeries`),
dual-indeterminate quotient power series
(`PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries`) with complement-free normal forms,
and the universal `ω`-continuous semiring extensions from `ℕ∞`
(`PaperLib.ContinuousSemiring.enatCastHom`,
`PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.liftENat`).

## Main definitions

* `PaperLib.MvPowerSeries.evalSeries`: `ω`-continuous evaluation of multivariate formal power
  series over finite indeterminate sets.
* `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.mk`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.lift`: quotient of dual-indeterminate
  formal power series by complementary variable products `X (.inl p) * X (.inr p) = 0`.
* `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.IsDualComplementFree`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.IsComplementFreeSeries`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.cfPart`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.ComplementFreeSeries`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.toComplementFree`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.complementFreeRingEquiv`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.complementFreeEquiv`: complement-free
  monomials, series, projection, and canonical isomorphism.
* `PaperLib.ContinuousSemiring.enatCastHom`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.liftENat`: universal `ω`-continuous
  semiring homomorphisms out of `ℕ∞` and `DualIndeterminatePowerSeries X ℕ∞`.

## Main results

* `PaperLib.MvPowerSeries.instNatOrderedSemiring`,
  `PaperLib.MvPowerSeries.instOmegaContinuousSemiring`,
  `PaperLib.MvPowerSeries.evalSeries_isOmegaContinuousHom`,
  `PaperLib.MvPowerSeries.evalSeries_eval_isOmegaContinuous`: `ω`-continuity of multivariate
  formal power series and their evaluation maps.
* `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.mk_eq_mk_iff`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.instOmegaContinuousSemiring`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.mk_isOmegaContinuousHom`:
  complement-free normal forms and `ω`-continuity of dual-indeterminate power series.
* `PaperLib.ContinuousSemiring.enatCastHom_isOmegaContinuousHom`,
  `PaperLib.ContinuousSemiring.enatCastHom_unique`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.liftENat_isOmegaContinuousHom`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.liftENat_existsUnique`: initiality of
  `ℕ∞` and universal property of `DualIndeterminatePowerSeries X ℕ∞`.
* `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.exists_mul_eq_zero_of_nonempty`,
  `PaperLib.ContinuousSemiring.DualIndeterminatePowerSeries.nat_not_omegaContinuousSemiring`:
  zero divisors and failure of `ω`-continuity over `ℕ`.

## References

* A. K. Salomaa and M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*,
  Springer-Verlag, New York, 1978, DOI `10.1007/978-1-4612-6264-0`.
* J. Esparza, S. Kiefer, and M. Luttenberger, *An Extension of Newton's Method to
  ω-Continuous Semirings*, Lecture Notes in Computer Science, Springer, 2007, pp. 157–168,
  DOI `10.1007/978-3-540-73208-2_17`.
* E. Grädel, N. Lücking, and M. Naaf, *Semiring Provenance for Büchi Games: Strategy Analysis
  with Absorptive Polynomials*, Electronic Proceedings in Theoretical Computer Science 346, 2021,
  pp. 67–82, DOI `10.4204/eptcs.346.5`.
-/

public section

/-! ### Multivariate Power Series over `ω`-Continuous Semirings -/

namespace PaperLib.MvPowerSeries
open _root_.MvPowerSeries
open PaperLib.ContinuousSemiring

theorem natLe_iff_forall_coeff {σ K : Type*} [Semiring K] {f g : MvPowerSeries σ K} :
    natLe f g ↔ ∀ m : σ →₀ ℕ, natLe (coeff m f) (coeff m g) := natLe_pi_iff

instance instNatOrderedSemiring {σ K : Type*} [Semiring K] [NatOrderedSemiring K] :
    NatOrderedSemiring (MvPowerSeries σ K) where
  natLe_antisymm hab hba := MvPowerSeries.ext fun m ↦
    natLe_antisymm (natLe_iff_forall_coeff.mp hab m) (natLe_iff_forall_coeff.mp hba m)

noncomputable instance instOmegaContinuousSemiring {σ K : Type*} [CommSemiring K]
    [OmegaContinuousSemiring K] : OmegaContinuousSemiring (MvPowerSeries σ K) where
  omegaSup f m := OmegaContinuousSemiring.omegaSup (fun n ↦ coeff m (f n))
  le_omegaSup hf n := natLe_iff_forall_coeff.mpr fun m ↦
    OmegaContinuousSemiring.le_omegaSup (fun k ↦ natLe_iff_forall_coeff.mp (hf k) m) n
  omegaSup_le hf hb := natLe_iff_forall_coeff.mpr fun m ↦
    OmegaContinuousSemiring.omegaSup_le (fun k ↦ natLe_iff_forall_coeff.mp (hf k) m)
      fun n ↦ natLe_iff_forall_coeff.mp (hb n) m
  mul_omegaSum_axiom c a := by
    classical
    refine MvPowerSeries.ext fun m ↦ ?_
    let osup : (ℕ → MvPowerSeries σ K) → MvPowerSeries σ K :=
      fun f m' ↦ OmegaContinuousSemiring.omegaSup (fun n ↦ coeff m' (f n))
    change coeff m (c * osup fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) =
      coeff m (osup fun n ↦ ∑ i ∈ Finset.range (n + 1), c * a i)
    rw [coeff_mul]
    have hL : ∑ p ∈ Finset.antidiagonal m,
        coeff p.1 c * coeff p.2 (osup fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) =
        omegaSum (fun i ↦ ∑ p ∈ Finset.antidiagonal m, coeff p.1 c * coeff p.2 (a i)) := by
      rw [← Finset.sum_omegaSum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      have ht : coeff p.2 (osup fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) =
          omegaSum (fun i ↦ coeff p.2 (a i)) := by
        change OmegaContinuousSemiring.omegaSup
            (fun n ↦ coeff p.2 (∑ i ∈ Finset.range (n + 1), a i)) = _
        rw [omegaSum_def]; congr 1; ext n; rw [map_sum]
      rw [ht, mul_omegaSum]
    have hR : coeff m (osup fun n ↦ ∑ i ∈ Finset.range (n + 1), c * a i) =
        omegaSum (fun i ↦ ∑ p ∈ Finset.antidiagonal m, coeff p.1 c * coeff p.2 (a i)) := by
      change OmegaContinuousSemiring.omegaSup
          (fun n ↦ coeff m (∑ i ∈ Finset.range (n + 1), c * a i)) = _
      rw [omegaSum_def]; congr 1; ext n; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ coeff_mul m c (a i)
    exact hL.trans hR.symm
  omegaSum_partition_axiom a p := by
    refine MvPowerSeries.ext fun m ↦ ?_
    let osup : (ℕ → MvPowerSeries σ K) → MvPowerSeries σ K :=
      fun f m' ↦ OmegaContinuousSemiring.omegaSup (fun n ↦ coeff m' (f n))
    change OmegaContinuousSemiring.omegaSup (fun k ↦ coeff m (∑ j ∈ Finset.range (k + 1),
        osup fun n ↦ ∑ i ∈ Finset.range (n + 1), if p i = j then a i else 0)) =
      OmegaContinuousSemiring.omegaSup (fun n ↦ coeff m (∑ i ∈ Finset.range (n + 1), a i))
    have h1 : (fun k ↦ coeff m (∑ j ∈ Finset.range (k + 1),
          osup fun n ↦ ∑ i ∈ Finset.range (n + 1), if p i = j then a i else 0)) =
        fun k ↦ ∑ j ∈ Finset.range (k + 1), OmegaContinuousSemiring.omegaSup (fun n ↦
          ∑ i ∈ Finset.range (n + 1), if p i = j then coeff m (a i) else 0) := by
      ext k; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change OmegaContinuousSemiring.omegaSup (fun n ↦
          coeff m (∑ i ∈ Finset.range (n + 1), if p i = j then a i else 0)) = _
      congr 1; ext n; rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [h1, (funext fun n ↦ map_sum _ _ _ :
      (fun n ↦ coeff m (∑ i ∈ Finset.range (n + 1), a i)) =
        fun n ↦ ∑ i ∈ Finset.range (n + 1), coeff m (a i))]
    exact OmegaContinuousSemiring.omegaSum_partition_axiom (fun i ↦ coeff m (a i)) p

section CoeffAPI
variable {σ K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
@[simp, grind =] theorem coeff_omegaSup (m : σ →₀ ℕ) (f : ℕ → MvPowerSeries σ K) :
    coeff m (OmegaContinuousSemiring.omegaSup f) =
      OmegaContinuousSemiring.omegaSup (fun n ↦ coeff m (f n)) := rfl

@[simp, grind =] theorem coeff_omegaSum (m : σ →₀ ℕ) (a : ℕ → MvPowerSeries σ K) :
    coeff m (omegaSum a) = omegaSum (fun n ↦ coeff m (a n)) := by
  rw [omegaSum_def, coeff_omegaSup, omegaSum_def]; congr 1; ext n; rw [map_sum]

theorem eq_omegaCountSum_monomial [Countable σ] (f : MvPowerSeries σ K) :
    f = omegaCountSum (fun m : σ →₀ ℕ ↦ monomial m (coeff m f)) := by
  classical
  refine MvPowerSeries.ext fun m₀ ↦ ?_
  have h1 : coeff m₀ (omegaCountSum (fun m : σ →₀ ℕ ↦ monomial m (coeff m f))) =
      omegaCountSum (fun m : σ →₀ ℕ ↦ coeff m₀ (monomial m (coeff m f))) := by
    rw [omegaCountSum_def, coeff_omegaSum, omegaCountSum_def]; congr 1; ext n
    cases @Encodable.decode₂ (σ →₀ ℕ) (Classical.choice (nonempty_encodable (σ →₀ ℕ))) n <;> simp
  rw [h1, omegaCountSum_eq_sum_of_support_subset (s := {m₀})]
  · simp
  · intro m hm; exact coeff_monomial_ne (Ne.symm (Finset.mem_singleton.not.mp hm)) (coeff m f)

theorem C_isOmegaContinuousHom : IsOmegaContinuousHom (C (σ := σ) (R := K)) := fun c _ ↦ by
  refine MvPowerSeries.ext fun m ↦ ?_
  change coeff m (C (OmegaContinuousSemiring.omegaSup c)) =
    OmegaContinuousSemiring.omegaSup (fun n ↦ coeff m (C (c n)))
  by_cases hm : m = 0
  · subst hm; simp [coeff_zero_C]
  · simp [coeff_C_of_ne_zero hm]
end CoeffAPI

theorem map_isOmegaContinuousHom {σ K L : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
    [CommSemiring L] [OmegaContinuousSemiring L] {φ : K →+* L}
    (hφ : IsOmegaContinuousHom φ) : IsOmegaContinuousHom (map (σ := σ) φ) := fun c hc ↦
  MvPowerSeries.ext fun m ↦ by
    change φ (coeff m (OmegaContinuousSemiring.omegaSup c)) =
      OmegaContinuousSemiring.omegaSup (fun n ↦ φ (coeff m (c n)))
    rw [coeff_omegaSup]
    exact hφ (fun n ↦ coeff m (c n)) (fun n ↦ natLe_iff_forall_coeff.mp (hc n) m)

theorem exists_equiv_nat_finsupp (σ : Type*) [Countable σ] [Nonempty σ] :
    Nonempty (ℕ ≃ (σ →₀ ℕ)) := by
  obtain ⟨s₀⟩ := ‹Nonempty σ›
  have hInf : Infinite (σ →₀ ℕ) := Infinite.of_injective _ (Finsupp.single_injective s₀)
  exact ⟨(nonempty_equiv_of_countable (α := ℕ) (β := σ →₀ ℕ)).some⟩

section EvalSeries
variable {σ K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]

/-- Evaluation of multivariate formal power series over finite `σ` at `φ : σ → K`. -/
@[expose] noncomputable def evalSeries [Finite σ] (φ : σ → K) : MvPowerSeries σ K →+* K where
  toFun f := omegaCountSum (fun m : σ →₀ ℕ ↦ coeff m f * m.prod fun s k ↦ φ s ^ k)
  map_zero' := by
    simp only [coeff_zero, zero_mul]
    exact omegaCountSum_eq_sum_of_support_subset (s := ∅) fun _ _ ↦ rfl
  map_one' := by
    classical
    rw [omegaCountSum_eq_sum_of_support_subset (s := {0})]
    · simp
    · intro m hm; simp [coeff_one, Finset.mem_singleton.not.mp hm]
  map_add' f g := by simp only [map_add, add_mul]; exact (omegaCountSum_add _ _).symm
  map_mul' f g := by
    classical
    have hm_add : ∀ a b : σ →₀ ℕ, ((a + b).prod fun s k ↦ φ s ^ k) =
        (a.prod fun s k ↦ φ s ^ k) * (b.prod fun s k ↦ φ s ^ k) :=
      fun a b ↦ Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
    have hfib := omegaCountSum_fiber
      (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
        (coeff p.1 f * coeff p.2 g) * (p.1 + p.2).prod fun s k ↦ φ s ^ k)
      (fun p ↦ p.1 + p.2)
    symm
    calc omegaCountSum (fun a ↦ coeff a f * a.prod fun s k ↦ φ s ^ k) *
          omegaCountSum (fun b ↦ coeff b g * b.prod fun s k ↦ φ s ^ k)
        = omegaCountSum (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
            (coeff p.1 f * p.1.prod fun s k ↦ φ s ^ k) *
            (coeff p.2 g * p.2.prod fun s k ↦ φ s ^ k)) := omegaCountSum_mul_omegaCountSum _ _
      _ = omegaCountSum (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
            (coeff p.1 f * coeff p.2 g) * (p.1 + p.2).prod fun s k ↦ φ s ^ k) := by
          congr 1; ext ⟨a, b⟩; rw [hm_add]; ring
      _ = omegaCountSum (fun m : σ →₀ ℕ ↦ omegaCountSum (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
            if p.1 + p.2 = m then
              (coeff p.1 f * coeff p.2 g) * (p.1 + p.2).prod fun s k ↦ φ s ^ k else 0)) :=
          hfib.symm
      _ = omegaCountSum (fun m : σ →₀ ℕ ↦ coeff m (f * g) * m.prod fun s k ↦ φ s ^ k) := by
          congr 1; ext m
          let v : (σ →₀ ℕ) × (σ →₀ ℕ) → K := fun p ↦ if p.1 + p.2 = m then
            (coeff p.1 f * coeff p.2 g) * (p.1 + p.2).prod fun s k ↦ φ s ^ k else 0
          change omegaCountSum v = _
          rw [omegaCountSum_eq_sum_of_support_subset (v := v) (s := Finset.antidiagonal m)]
          · rw [coeff_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun p hp ↦ by simp [v, Finset.mem_antidiagonal.mp hp]
          · intro p hp; simp [v, Finset.mem_antidiagonal.not.mp hp]

theorem evalSeries_def [Finite σ] (φ : σ → K) (f : MvPowerSeries σ K) :
    evalSeries φ f = omegaCountSum (fun m : σ →₀ ℕ ↦ coeff m f * m.prod fun s k ↦ φ s ^ k) := rfl

@[simp] theorem evalSeries_monomial [Finite σ] (φ : σ → K) (m : σ →₀ ℕ) (a : K) :
    evalSeries φ (monomial m a) = a * m.prod fun s k ↦ φ s ^ k := by
  classical
  rw [evalSeries_def, omegaCountSum_eq_sum_of_support_subset (s := {m})]
  · simp
  · intro k hk; rw [coeff_monomial_ne (Finset.mem_singleton.not.mp hk) a, zero_mul]

@[simp] theorem evalSeries_C [Finite σ] (φ : σ → K) (a : K) : evalSeries φ (C a) = a := by
  rw [← monomial_zero_eq_C_apply, evalSeries_monomial, Finsupp.prod_zero_index, mul_one]

@[simp] theorem evalSeries_X [Finite σ] (φ : σ → K) (s : σ) : evalSeries φ (X s) = φ s := by
  rw [X_def, evalSeries_monomial, one_mul,
    Finsupp.prod_single_index (h := fun s k ↦ φ s ^ k) (pow_zero _), pow_one]

theorem evalSeries_isEmpty [IsEmpty σ] (φ : σ → K) (f : MvPowerSeries σ K) :
    evalSeries φ f = coeff 0 f := by
  rw [evalSeries_def, omegaCountSum_eq_sum_of_support_subset (s := {0})]
  · simp
  · intro m hm; exact absurd (Subsingleton.elim m 0) (Finset.mem_singleton.not.mp hm)

theorem evalSeries_eq_omegaSum [Finite σ] (φ : σ → K) (f : MvPowerSeries σ K)
    (e : ℕ ≃ (σ →₀ ℕ)) :
    evalSeries φ f = omegaSum (fun n ↦ coeff (e n) f * (e n).prod fun s k ↦ φ s ^ k) :=
  omegaCountSum_eq_omegaSum_of_equiv e fun m ↦ coeff m f * m.prod fun s k ↦ φ s ^ k

theorem evalSeries_eq_omegaSum_fintype [Fintype σ] (φ : σ → K)
    (f : MvPowerSeries σ K) (e : ℕ ≃ (σ →₀ ℕ)) :
    evalSeries φ f = omegaSum (fun n ↦ coeff (e n) f * ∏ s : σ, φ s ^ (e n) s) := by
  rw [evalSeries_eq_omegaSum φ f e]; congr 1; ext n; rw [Finsupp.prod_pow]

theorem evalSeries_isOmegaContinuousHom [Finite σ] (φ : σ → K) :
    IsOmegaContinuousHom (evalSeries φ) := by
  intro c hc; simp only [evalSeries_def, Function.comp_def]; rw [← omegaCountSum_omegaSup]
  · congr 1; ext m; rw [coeff_omegaSup, omegaSup_mul (fun n ↦ natLe_iff_forall_coeff.mp (hc n) m)]
  · intro m n; exact (natLe_iff_forall_coeff.mp (hc n) m).mul (natLe_refl _)

theorem evalSeries_eval_isOmegaContinuous [Finite σ] (f : MvPowerSeries σ K) :
    IsOmegaContinuous (fun φ : σ → K ↦ evalSeries φ f) := by
  have hprod : ∀ m : σ →₀ ℕ, IsOmegaContinuous (fun φ : σ → K ↦ m.prod fun s k ↦ φ s ^ k) := by
    classical
    intro m; induction m using Finsupp.induction with
    | zero => simpa using IsOmegaContinuous.const (A := σ → K) (1 : K)
    | single_add s k m _ _ ih =>
      have hpow : ∀ n : ℕ, IsOmegaContinuous (fun φ : σ → K ↦ φ s ^ n) := fun n ↦ by
        induction n with
        | zero => simpa using IsOmegaContinuous.const (A := σ → K) (1 : K)
        | succ n ihn =>
          have hcoord : IsOmegaContinuous (fun φ : σ → K ↦ φ s) :=
            ⟨fun _ _ h ↦ natLe_pi_iff.mp h s, fun _ _ ↦ rfl⟩
          simpa [pow_succ] using ihn.mul hcoord
      have hEq : (fun φ : σ → K ↦ (Finsupp.single s k + m).prod fun a b ↦ φ a ^ b) =
          fun φ ↦ φ s ^ k * m.prod fun a b ↦ φ a ^ b := by
        ext φ; rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun a b ↦ φ a ^ b) (pow_zero _)]
      rw [hEq]; exact (hpow k).mul ih
  refine ⟨fun φ ψ h ↦ omegaSum_mono fun n ↦ ?_, fun c hc ↦ ?_⟩
  · cases @Encodable.decode₂ (σ →₀ ℕ) (Classical.choice (nonempty_encodable (σ →₀ ℕ))) n with
    | none => exact natLe_refl 0 | some m => exact (natLe_refl _).mul ((hprod m).1 h)
  · simp only [evalSeries_def, Function.comp_def]; rw [← omegaCountSum_omegaSup]
    · congr 1; ext m
      have h2 := (hprod m).2 c hc; dsimp only [Function.comp_def] at h2
      rw [h2, mul_omegaSup _ fun n ↦ (hprod m).1 (hc n)]
    · intro m n; exact (natLe_refl _).mul ((hprod m).1 (hc n))
end EvalSeries

end PaperLib.MvPowerSeries

/-! ### Dual-Indeterminate Power Series and Universal Property from `ℕ∞` -/

namespace PaperLib.ContinuousSemiring

/-- Quotient of `MvPowerSeries (X ⊕ X) K` by `X (.inl p) * X (.inr p) = 0` for all `p : X`. -/
@[expose] def DualIndeterminatePowerSeries (X K : Type*) [CommSemiring K] : Type _ :=
  RingQuot fun f g : MvPowerSeries (X ⊕ X) K ↦
    ∃ p : X, f = MvPowerSeries.X (.inl p) * MvPowerSeries.X (.inr p) ∧ g = 0

namespace DualIndeterminatePowerSeries
section QuotientAPI
variable {X K : Type*} [CommSemiring K]

noncomputable instance instCommSemiring : CommSemiring (DualIndeterminatePowerSeries X K) :=
  inferInstanceAs (CommSemiring (RingQuot _))

noncomputable instance instInhabited : Inhabited (DualIndeterminatePowerSeries X K) := ⟨0⟩

/-- Quotient projection `MvPowerSeries (X ⊕ X) K →+* DualIndeterminatePowerSeries X K`. -/
@[expose] noncomputable def mk : MvPowerSeries (X ⊕ X) K →+* DualIndeterminatePowerSeries X K :=
  RingQuot.mkRingHom _

theorem mk_def : (mk : MvPowerSeries (X ⊕ X) K →+* DualIndeterminatePowerSeries X K) =
    RingQuot.mkRingHom _ := rfl

theorem mk_surjective : Function.Surjective (mk (X := X) (K := K)) :=
  RingQuot.mkRingHom_surjective _

@[simp, grind =] theorem mk_X_inl_mul_X_inr (p : X) :
    (mk (MvPowerSeries.X (.inl p) : MvPowerSeries (X ⊕ X) K)) *
      mk (MvPowerSeries.X (.inr p)) = 0 := by
  rw [← map_mul, ← map_zero mk]
  exact RingQuot.mkRingHom_rel (r := fun f g : MvPowerSeries (X ⊕ X) K ↦
    ∃ p : X, f = MvPowerSeries.X (.inl p) * MvPowerSeries.X (.inr p) ∧ g = 0) ⟨p, rfl, rfl⟩

@[ext 1100] theorem ext {A : Type*} [Semiring A]
    {φ ψ : DualIndeterminatePowerSeries X K →+* A} (h : φ.comp mk = ψ.comp mk) : φ = ψ :=
  RingQuot.ringQuot_ext φ ψ h

/-- Universal factoring equivalence for homomorphisms vanishing on `X (.inl p) * X (.inr p)`. -/
@[expose] noncomputable def lift {A : Type*} [Semiring A] :
    { φ : MvPowerSeries (X ⊕ X) K →+* A //
      ∀ p : X, φ (MvPowerSeries.X (.inl p) * MvPowerSeries.X (.inr p)) = 0 } ≃
      (DualIndeterminatePowerSeries X K →+* A) where
  toFun φ := RingQuot.lift ⟨φ.1, by rintro _ _ ⟨p, rfl, rfl⟩; rw [φ.2 p, map_zero]⟩
  invFun ψ := ⟨ψ.comp mk, fun p ↦ by
    rw [RingHom.coe_comp, Function.comp_apply, map_mul, mk_X_inl_mul_X_inr, map_zero]⟩
  left_inv φ := Subtype.ext <| by
    ext f; change RingQuot.lift _ (mk f) = φ.1 f; exact RingQuot.lift_mkRingHom_apply φ.1 _ f
  right_inv ψ := by
    ext f; change RingQuot.lift _ (mk f) = ψ (mk f); exact RingQuot.lift_mkRingHom_apply _ _ f

theorem lift_def {A : Type*} [Semiring A]
    (φ : { φ : MvPowerSeries (X ⊕ X) K →+* A //
      ∀ p : X, φ (MvPowerSeries.X (.inl p) * MvPowerSeries.X (.inr p)) = 0 }) :
    lift φ = RingQuot.lift ⟨φ.1, by rintro _ _ ⟨p, rfl, rfl⟩; rw [φ.2 p, map_zero]⟩ := rfl

@[simp, grind =] theorem lift_mk {A : Type*} [Semiring A] (φ : MvPowerSeries (X ⊕ X) K →+* A)
    (hφ : ∀ p : X, φ (MvPowerSeries.X (.inl p) * MvPowerSeries.X (.inr p)) = 0)
    (f : MvPowerSeries (X ⊕ X) K) : lift ⟨φ, hφ⟩ (mk f) = φ f :=
  RingQuot.lift_mkRingHom_apply φ _ f

theorem lift_unique {A : Type*} [Semiring A] (φ : MvPowerSeries (X ⊕ X) K →+* A)
    (hφ : ∀ p : X, φ (MvPowerSeries.X (.inl p) * MvPowerSeries.X (.inr p)) = 0)
    (ψ : DualIndeterminatePowerSeries X K →+* A) (hψ : ψ.comp mk = φ) :
    ψ = lift ⟨φ, hφ⟩ := by ext f; simp [← hψ]
end QuotientAPI

section ComplementFree

section
variable {X : Type*}
/-- Predicate asserting no dual variable pair `(.inl p, .inr p)` both occur in monomial `m`. -/
@[expose] def IsDualComplementFree (m : (X ⊕ X) →₀ ℕ) : Prop :=
  ∀ p : X, m (.inl p) = 0 ∨ m (.inr p) = 0

theorem isDualComplementFree_def (m : (X ⊕ X) →₀ ℕ) :
    IsDualComplementFree m = ∀ p : X, m (.inl p) = 0 ∨ m (.inr p) = 0 := rfl

@[grind =] theorem isDualComplementFree_iff {m : (X ⊕ X) →₀ ℕ} :
    IsDualComplementFree m ↔ ∀ p : X, m (.inl p) = 0 ∨ m (.inr p) = 0 := Iff.rfl

theorem isDualComplementFree_zero (X : Type*) : IsDualComplementFree (0 : (X ⊕ X) →₀ ℕ) :=
  fun _ ↦ Or.inl rfl

theorem isDualComplementFree_single (s : X ⊕ X) (n : ℕ) :
    IsDualComplementFree (Finsupp.single s n) := fun _ ↦ by
  rcases s with q | q <;> [right; left] <;> exact Finsupp.single_eq_of_ne (by simp)

theorem isDualComplementFree_mono {m₁ m₂ : (X ⊕ X) →₀ ℕ} (h : m₁ ≤ m₂)
    (hm₂ : IsDualComplementFree m₂) : IsDualComplementFree m₁ := fun p ↦ by
  rcases hm₂ p with hl | hr
  · exact Or.inl (Nat.eq_zero_of_le_zero ((h (.inl p)).trans_eq hl))
  · exact Or.inr (Nat.eq_zero_of_le_zero ((h (.inr p)).trans_eq hr))
end

section SemiringCF
section
variable {X K : Type*} [Semiring K]
/-- Predicate asserting a power series is supported solely on complement-free monomials. -/
@[expose] def IsComplementFreeSeries (f : MvPowerSeries (X ⊕ X) K) : Prop :=
  ∀ m : (X ⊕ X) →₀ ℕ, ¬ IsDualComplementFree m → MvPowerSeries.coeff m f = 0

theorem isComplementFreeSeries_def (f : MvPowerSeries (X ⊕ X) K) : IsComplementFreeSeries f =
    ∀ m : (X ⊕ X) →₀ ℕ, ¬ IsDualComplementFree m → MvPowerSeries.coeff m f = 0 := rfl

@[grind =] theorem isComplementFreeSeries_iff {f : MvPowerSeries (X ⊕ X) K} :
    IsComplementFreeSeries f ↔
      ∀ m : (X ⊕ X) →₀ ℕ, ¬ IsDualComplementFree m → MvPowerSeries.coeff m f = 0 := Iff.rfl
end
theorem isComplementFreeSeries_zero (X K : Type*) [Semiring K] :
    IsComplementFreeSeries (0 : MvPowerSeries (X ⊕ X) K) := fun _ _ ↦ rfl

theorem isComplementFreeSeries_one (X K : Type*) [Semiring K] :
    IsComplementFreeSeries (1 : MvPowerSeries (X ⊕ X) K) := fun m hm ↦ by
  classical
  rw [MvPowerSeries.coeff_one]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ isDualComplementFree_zero X) hm
section
variable {X K : Type*} [Semiring K]
theorem isComplementFreeSeries_add {f g : MvPowerSeries (X ⊕ X) K} (hf : IsComplementFreeSeries f)
    (hg : IsComplementFreeSeries g) : IsComplementFreeSeries (f + g) := fun m hm ↦ by
  simp [hf m hm, hg m hm]

theorem isComplementFreeSeries_C (a : K) :
    IsComplementFreeSeries (MvPowerSeries.C a : MvPowerSeries (X ⊕ X) K) := fun m hm ↦ by
  classical
  rw [MvPowerSeries.coeff_C]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ isDualComplementFree_zero X) hm

theorem isComplementFreeSeries_X (s : X ⊕ X) :
    IsComplementFreeSeries (MvPowerSeries.X s : MvPowerSeries (X ⊕ X) K) := fun m hm ↦ by
  classical
  rw [MvPowerSeries.coeff_X]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ isDualComplementFree_single s 1) hm

/-- Projection keeping only complement-free monomial coefficients of a dual power series. -/
@[expose] noncomputable def cfPart (f : MvPowerSeries (X ⊕ X) K) : MvPowerSeries (X ⊕ X) K :=
  fun m ↦ by classical exact if IsDualComplementFree m then MvPowerSeries.coeff m f else 0

theorem cfPart_def (f : MvPowerSeries (X ⊕ X) K) : cfPart f =
    fun m ↦ by classical exact if IsDualComplementFree m then MvPowerSeries.coeff m f else 0 := rfl

@[simp, grind =] theorem coeff_cfPart (f : MvPowerSeries (X ⊕ X) K) (m : (X ⊕ X) →₀ ℕ)
    [Decidable (IsDualComplementFree m)] : MvPowerSeries.coeff m (cfPart f) =
    if IsDualComplementFree m then MvPowerSeries.coeff m f else 0 := by
  have h1 : MvPowerSeries.coeff m (cfPart f) = @ite _ (IsDualComplementFree m)
      (Classical.propDecidable _) (MvPowerSeries.coeff m f) 0 := rfl
  rw [h1]; split_ifs <;> rfl

theorem isComplementFreeSeries_cfPart (f : MvPowerSeries (X ⊕ X) K) :
    IsComplementFreeSeries (cfPart f) := by
  classical
  intro m hm; simp [hm]
end
@[simp] theorem cfPart_zero (X K : Type*) [Semiring K] :
    cfPart (0 : MvPowerSeries (X ⊕ X) K) = 0 := by
  classical
  ext m; simp

@[simp] theorem cfPart_one (X K : Type*) [Semiring K] :
    cfPart (1 : MvPowerSeries (X ⊕ X) K) = 1 := by
  classical
  ext m; simp only [coeff_cfPart]
  split_ifs with hm; exacts [rfl, (isComplementFreeSeries_one X K m hm).symm]
section
variable {X K : Type*} [Semiring K]
@[simp] theorem cfPart_add (f g : MvPowerSeries (X ⊕ X) K) :
    cfPart (f + g) = cfPart f + cfPart g := by
  classical
  ext m; simp only [coeff_cfPart, map_add]; split_ifs <;> simp

@[simp] theorem cfPart_cfPart (f : MvPowerSeries (X ⊕ X) K) : cfPart (cfPart f) = cfPart f := by
  classical
  ext m; simp only [coeff_cfPart]; split_ifs <;> rfl

theorem cfPart_eq_self_iff {f : MvPowerSeries (X ⊕ X) K} :
    cfPart f = f ↔ IsComplementFreeSeries f := by
  classical
  refine ⟨fun h ↦ h ▸ isComplementFreeSeries_cfPart f, fun hf ↦ MvPowerSeries.ext fun m ↦ ?_⟩
  rw [coeff_cfPart]; split_ifs with hm; exacts [rfl, (hf m hm).symm]

theorem cfPart_mul_cfPart (f g : MvPowerSeries (X ⊕ X) K) :
    cfPart (cfPart f * cfPart g) = cfPart (f * g) := by
  classical
  ext m; simp only [coeff_cfPart, MvPowerSeries.coeff_mul]; split_ifs with hm
  · refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
    simp [isDualComplementFree_mono (hp ▸ le_self_add) hm,
      isDualComplementFree_mono (hp ▸ le_add_self) hm]
  · rfl

@[simp] theorem cfPart_X_inl_mul_X_inr (p : X) :
    cfPart ((MvPowerSeries.X (.inl p) : MvPowerSeries (X ⊕ X) K) *
      MvPowerSeries.X (.inr p)) = 0 := by
  classical
  ext m; simp only [coeff_cfPart, MvPowerSeries.coeff_zero]; split_ifs with hm
  · rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
      MvPowerSeries.coeff_monomial]
    split_ifs with h; exacts [(by have hp := hm p; rw [h] at hp; simp at hp), rfl]
  · rfl
end

/-- Complement-free formal power series carrier, carrying truncated product `cfPart (f * g)`. -/
structure ComplementFreeSeries (X K : Type*) [Semiring K] where
  /-- Underlying multivariate formal power series in `X ⊕ X`. -/
  val : MvPowerSeries (X ⊕ X) K
  /-- Certificate that all coefficients on non-complement-free monomials vanish. -/
  prop : IsComplementFreeSeries val

@[ext] theorem ComplementFreeSeries.ext {X K : Type*} [Semiring K]
    {a b : ComplementFreeSeries X K} (h : a.val = b.val) :
    a = b := by cases a; cases b; cases h; rfl
end SemiringCF

section
variable {X K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
theorem cfPart_omegaSup (f : ℕ → MvPowerSeries (X ⊕ X) K) :
    cfPart (OmegaContinuousSemiring.omegaSup f) =
      OmegaContinuousSemiring.omegaSup (fun n ↦ cfPart (f n)) := by
  classical
  refine MvPowerSeries.ext fun m ↦ ?_
  rw [coeff_cfPart, MvPowerSeries.coeff_omegaSup, MvPowerSeries.coeff_omegaSup]
  simp_rw [coeff_cfPart]; split_ifs <;> simp

theorem cfPart_omegaSum (a : ℕ → MvPowerSeries (X ⊕ X) K) :
    cfPart (omegaSum a) = omegaSum (fun n ↦ cfPart (a n)) := by
  rw [omegaSum_def, cfPart_omegaSup, omegaSum_def]; congr 1; apply funext; intro n
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ a (n + 1), cfPart_add, ih,
      ← Finset.sum_range_succ (fun k ↦ cfPart (a k)) (n + 1)]
end

noncomputable instance instCommSemiringComplementFreeSeries {X K : Type*} [CommSemiring K] :
    CommSemiring (ComplementFreeSeries X K) where
  add a b := ⟨a.1 + b.1, isComplementFreeSeries_add a.2 b.2⟩
  add_assoc a b c := ComplementFreeSeries.ext (add_assoc a.1 b.1 c.1)
  zero := ⟨0, isComplementFreeSeries_zero X K⟩
  zero_add a := ComplementFreeSeries.ext (zero_add a.1)
  add_zero a := ComplementFreeSeries.ext (add_zero a.1)
  nsmul n a := ⟨n • a.1, fun m hm ↦ by rw [map_nsmul, a.2 m hm, smul_zero]⟩
  nsmul_zero a := ComplementFreeSeries.ext (zero_smul ℕ a.1)
  nsmul_succ n a := ComplementFreeSeries.ext (succ_nsmul a.1 n)
  add_comm a b := ComplementFreeSeries.ext (add_comm a.1 b.1)
  mul a b := ⟨cfPart (a.1 * b.1), isComplementFreeSeries_cfPart _⟩
  left_distrib a b c := ComplementFreeSeries.ext <| by
    change cfPart (a.1 * (b.1 + c.1)) = cfPart (a.1 * b.1) + cfPart (a.1 * c.1)
    rw [mul_add, cfPart_add]
  right_distrib a b c := ComplementFreeSeries.ext <| by
    change cfPart ((a.1 + b.1) * c.1) = cfPart (a.1 * c.1) + cfPart (b.1 * c.1)
    rw [add_mul, cfPart_add]
  zero_mul a := ComplementFreeSeries.ext <| by
    change cfPart (0 * a.1) = 0; rw [zero_mul, cfPart_zero]
  mul_zero a := ComplementFreeSeries.ext <| by
    change cfPart (a.1 * 0) = 0; rw [mul_zero, cfPart_zero]
  mul_assoc a b c := ComplementFreeSeries.ext <| by
    calc cfPart (cfPart (a.1 * b.1) * c.1)
        = cfPart (cfPart (a.1 * b.1) * cfPart c.1) := by rw [cfPart_eq_self_iff.mpr c.2]
      _ = cfPart (a.1 * b.1 * c.1) := cfPart_mul_cfPart _ _
      _ = cfPart (a.1 * (b.1 * c.1)) := by rw [mul_assoc]
      _ = cfPart (cfPart a.1 * cfPart (b.1 * c.1)) := (cfPart_mul_cfPart _ _).symm
      _ = cfPart (a.1 * cfPart (b.1 * c.1)) := by rw [cfPart_eq_self_iff.mpr a.2]
  one := ⟨1, isComplementFreeSeries_one X K⟩
  one_mul a := ComplementFreeSeries.ext <| by
    change cfPart (1 * a.1) = a.1; rw [one_mul, cfPart_eq_self_iff.mpr a.2]
  mul_one a := ComplementFreeSeries.ext <| by
    change cfPart (a.1 * 1) = a.1; rw [mul_one, cfPart_eq_self_iff.mpr a.2]
  mul_comm a b := ComplementFreeSeries.ext <| by
    change cfPart (a.1 * b.1) = cfPart (b.1 * a.1); rw [mul_comm]

/-- Canonical semiring homomorphism onto complement-free formal power series. -/
@[expose] noncomputable def toComplementFree {X K : Type*} [CommSemiring K] :
    DualIndeterminatePowerSeries X K →+* ComplementFreeSeries X K :=
  lift ⟨{ toFun := fun f ↦ ⟨cfPart f, isComplementFreeSeries_cfPart f⟩
          map_one' := ComplementFreeSeries.ext (cfPart_one X K)
          map_mul' := fun f g ↦ ComplementFreeSeries.ext (cfPart_mul_cfPart f g).symm
          map_zero' := ComplementFreeSeries.ext (cfPart_zero X K)
          map_add' := fun f g ↦ ComplementFreeSeries.ext (cfPart_add f g) },
    fun p ↦ ComplementFreeSeries.ext (cfPart_X_inl_mul_X_inr p)⟩

theorem mk_cfPart_eq {X K : Type*} [Finite X] [CommSemiring K]
    (f : MvPowerSeries (X ⊕ X) K) : mk (cfPart f) = mk f := by
  classical
  let _ := Fintype.ofFinite X
  let δ : X → (X ⊕ X) →₀ ℕ := fun p ↦ Finsupp.single (.inl p) 1 + Finsupp.single (.inr p) 1
  have hwitness : ∀ m : (X ⊕ X) →₀ ℕ, ¬ IsDualComplementFree m →
      ∃ p : X, m (.inl p) ≠ 0 ∧ m (.inr p) ≠ 0 := fun m hm ↦ by
    rw [isDualComplementFree_def] at hm; push Not at hm; exact hm
  let chosenP : ∀ m : (X ⊕ X) →₀ ℕ, ¬ IsDualComplementFree m → X :=
    fun m hm ↦ (hwitness m hm).choose
  let q : X → MvPowerSeries (X ⊕ X) K := fun p k ↦ if h : ¬ IsDualComplementFree (k + δ p)
    then if chosenP (k + δ p) h = p then MvPowerSeries.coeff (k + δ p) f else 0 else 0
  have hdecomp : f = cfPart f +
      ∑ p : X, (MvPowerSeries.X (.inl p) * MvPowerSeries.X (.inr p)) * q p := by
    refine MvPowerSeries.ext fun m ↦ ?_
    have hterm : ∀ p : X, MvPowerSeries.coeff m
        ((MvPowerSeries.X (.inl p) * MvPowerSeries.X (.inr p)) * q p) =
        if h : ¬ IsDualComplementFree m then
          (if chosenP m h = p then MvPowerSeries.coeff m f else 0) else 0 := fun p ↦ by
      have hX : (MvPowerSeries.X (.inl p) : MvPowerSeries (X ⊕ X) K) * MvPowerSeries.X (.inr p) =
          MvPowerSeries.monomial (δ p) 1 := by
        rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul]
      rw [hX, MvPowerSeries.coeff_monomial_mul, one_mul]
      by_cases hδ : δ p ≤ m
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hδ).elim)]
        change (if h : ¬ IsDualComplementFree (m - δ p + δ p) then
            (if chosenP (m - δ p + δ p) h = p then MvPowerSeries.coeff (m - δ p + δ p) f else 0)
          else 0) = _
        rw [tsub_add_cancel_of_le hδ]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hδ h).elim)]
        by_cases hncf : ¬ IsDualComplementFree m
        · have hcp : chosenP m hncf ≠ p := fun heq ↦ hδ <| by
            have hspec : m (.inl p) ≠ 0 ∧ m (.inr p) ≠ 0 := by
              simpa [chosenP, heq] using (hwitness m hncf).choose_spec
            intro s; rcases eq_or_ne s (.inl p) with rfl | hsl
            · simp [δ, Nat.succ_le_of_lt (Nat.pos_of_ne_zero hspec.1)]
            · rcases eq_or_ne s (.inr p) with rfl | hsr
              · simp [δ, Nat.succ_le_of_lt (Nat.pos_of_ne_zero hspec.2)]
              · simp [δ, hsl.symm, hsr.symm]
          rw [dite_eq_left hncf, ite_eq_right_iff.mpr (fun h ↦ (hcp h).elim)]
        · rw [dite_eq_right hncf]
    rw [map_add, map_sum, coeff_cfPart]; simp_rw [hterm]
    by_cases hncf : ¬ IsDualComplementFree m
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hncf h).elim)]; simp [hncf, Finset.sum_ite_eq]
    · have hcf : IsDualComplementFree m := not_not.mp hncf; simp [hcf]
  have hmk := congrArg mk hdecomp; rw [map_add, map_sum] at hmk
  have hzero : ∑ p : X, mk ((MvPowerSeries.X (.inl p) * MvPowerSeries.X (.inr p)) * q p) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [map_mul, map_mul, mk_X_inl_mul_X_inr, zero_mul]
  rw [hzero, add_zero] at hmk; exact hmk.symm

private lemma toComplementFree_mk {X K : Type*} [CommSemiring K] (f : MvPowerSeries (X ⊕ X) K) :
    (toComplementFree (mk f)).val = cfPart f := by rw [toComplementFree, lift_mk]; rfl

section FiniteDual
variable {X K : Type*} [Finite X] [CommSemiring K]

theorem mk_eq_mk_iff {f g : MvPowerSeries (X ⊕ X) K} : mk f = mk g ↔ cfPart f = cfPart g :=
  ⟨fun h ↦ by simpa [toComplementFree_mk] using congrArg (fun x ↦ (toComplementFree x).val) h,
    fun h ↦ by rw [← mk_cfPart_eq f, ← mk_cfPart_eq g, h]⟩

/-- Canonical semiring isomorphism `DualIndeterminatePowerSeries X K ≃+* ComplementFreeSeries`. -/
@[expose] noncomputable def complementFreeRingEquiv :
    DualIndeterminatePowerSeries X K ≃+* ComplementFreeSeries X K where
  toFun x := toComplementFree x
  invFun g := mk g.val
  left_inv x := by
    rcases mk_surjective x with ⟨f, rfl⟩
    change mk (toComplementFree (mk f)).val = mk f; rw [toComplementFree_mk, mk_cfPart_eq]
  right_inv g := ComplementFreeSeries.ext <| by
    change (toComplementFree (mk g.val)).val = g.val
    rw [toComplementFree_mk, cfPart_eq_self_iff.mpr g.prop]
  map_mul' := toComplementFree.map_mul'
  map_add' := toComplementFree.map_add'

/-- Equivalence identifying `DualIndeterminatePowerSeries X K` with complement-free series. -/
@[expose] noncomputable def complementFreeEquiv :
    DualIndeterminatePowerSeries X K ≃
      { f : MvPowerSeries (X ⊕ X) K // IsComplementFreeSeries f } where
  toFun x := ⟨(toComplementFree x).val, (toComplementFree x).prop⟩
  invFun g := mk g.1
  left_inv x := complementFreeRingEquiv.left_inv x
  right_inv g := Subtype.ext <| by
    change (toComplementFree (mk g.1)).val = g.1
    rw [toComplementFree_mk, cfPart_eq_self_iff.mpr g.2]

@[simp, grind =] theorem complementFreeEquiv_mk (f : MvPowerSeries (X ⊕ X) K) :
    (complementFreeEquiv (mk f)).1 = cfPart f := toComplementFree_mk f

@[simp, grind =] theorem complementFreeEquiv_symm_apply
    (g : { f : MvPowerSeries (X ⊕ X) K // IsComplementFreeSeries f }) :
    complementFreeEquiv.symm g = mk g.1 := rfl

@[simp] theorem mk_complementFreeEquiv (x : DualIndeterminatePowerSeries X K) :
    mk (complementFreeEquiv x).1 = x := complementFreeEquiv.left_inv x

@[simp] theorem complementFreeEquiv_zero :
    (complementFreeEquiv (0 : DualIndeterminatePowerSeries X K)).1 = 0 := by
  rw [← map_zero mk, complementFreeEquiv_mk, cfPart_zero]

@[simp] theorem complementFreeEquiv_one :
    (complementFreeEquiv (1 : DualIndeterminatePowerSeries X K)).1 = 1 := by
  rw [← map_one mk, complementFreeEquiv_mk, cfPart_one]

@[simp] theorem complementFreeEquiv_add (x y : DualIndeterminatePowerSeries X K) :
    (complementFreeEquiv (x + y)).1 = (complementFreeEquiv x).1 + (complementFreeEquiv y).1 := by
  rcases mk_surjective x with ⟨f, rfl⟩; rcases mk_surjective y with ⟨g, rfl⟩
  rw [← map_add, complementFreeEquiv_mk, complementFreeEquiv_mk, complementFreeEquiv_mk, cfPart_add]

@[simp] theorem complementFreeEquiv_mul (x y : DualIndeterminatePowerSeries X K) :
    (complementFreeEquiv (x * y)).1 =
      cfPart ((complementFreeEquiv x).1 * (complementFreeEquiv y).1) := by
  rcases mk_surjective x with ⟨f, rfl⟩; rcases mk_surjective y with ⟨g, rfl⟩
  rw [← map_mul, complementFreeEquiv_mk, complementFreeEquiv_mk, complementFreeEquiv_mk,
    cfPart_mul_cfPart]

instance instNontrivial [Nontrivial K] : Nontrivial (DualIndeterminatePowerSeries X K) :=
  ⟨⟨0, 1, fun h ↦ (zero_ne_one (α := MvPowerSeries (X ⊕ X) K))
    (by simpa using congrArg (fun x ↦ (complementFreeEquiv x).1) h)⟩⟩

theorem natLe_iff_complementFree {x y : DualIndeterminatePowerSeries X K} :
    natLe x y ↔ natLe (complementFreeEquiv x).1 (complementFreeEquiv y).1 := by
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨(complementFreeEquiv z).1, by rw [complementFreeEquiv_add]⟩
  · rintro ⟨c, hc⟩; refine ⟨mk (cfPart c), complementFreeEquiv.injective (Subtype.ext ?_)⟩
    have hcf := congrArg cfPart hc
    rw [cfPart_add, cfPart_eq_self_iff.mpr (complementFreeEquiv x).2,
      cfPart_eq_self_iff.mpr (complementFreeEquiv y).2] at hcf
    simpa [complementFreeEquiv_add, complementFreeEquiv_mk] using hcf

instance instNatOrderedSemiring [NatOrderedSemiring K] :
    NatOrderedSemiring (DualIndeterminatePowerSeries X K) where
  natLe_antisymm hab hba := complementFreeEquiv.injective <| Subtype.ext <|
    natLe_antisymm (natLe_iff_complementFree.mp hab) (natLe_iff_complementFree.mp hba)

private lemma isComplementFreeSeries_omegaSup [OmegaContinuousSemiring K]
    (f : ℕ → DualIndeterminatePowerSeries X K) :
    IsComplementFreeSeries
      (OmegaContinuousSemiring.omegaSup (fun n ↦ (complementFreeEquiv (f n)).1)) := fun m hm ↦ by
  rw [MvPowerSeries.coeff_omegaSup]
  have hz : (fun n ↦ MvPowerSeries.coeff m (complementFreeEquiv (f n)).1) = fun _ ↦ 0 :=
    funext fun n ↦ (complementFreeEquiv (f n)).2 m hm
  rw [hz, omegaSup_const]

private lemma complementFreeEquiv_sum_range (u : ℕ → DualIndeterminatePowerSeries X K) (n : ℕ) :
    (complementFreeEquiv (∑ i ∈ Finset.range (n + 1), u i)).1 =
      ∑ i ∈ Finset.range (n + 1), (complementFreeEquiv (u i)).1 := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ u (n + 1), complementFreeEquiv_add, ih,
      Finset.sum_range_succ (fun i ↦ (complementFreeEquiv (u i)).1) (n + 1)]

noncomputable instance instOmegaContinuousSemiring [OmegaContinuousSemiring K] :
    OmegaContinuousSemiring (DualIndeterminatePowerSeries X K) where
  omegaSup f := mk (OmegaContinuousSemiring.omegaSup (fun n ↦ (complementFreeEquiv (f n)).1))
  le_omegaSup hf n := by
    rw [natLe_iff_complementFree, complementFreeEquiv_mk,
      cfPart_eq_self_iff.mpr (isComplementFreeSeries_omegaSup _)]
    exact OmegaContinuousSemiring.le_omegaSup (fun k ↦ natLe_iff_complementFree.mp (hf k)) n
  omegaSup_le hf hb := by
    rw [natLe_iff_complementFree, complementFreeEquiv_mk,
      cfPart_eq_self_iff.mpr (isComplementFreeSeries_omegaSup _)]
    exact OmegaContinuousSemiring.omegaSup_le (fun k ↦ natLe_iff_complementFree.mp (hf k))
      fun n ↦ natLe_iff_complementFree.mp (hb n)
  mul_omegaSum_axiom c a := by
    let osup : (ℕ → DualIndeterminatePowerSeries X K) → DualIndeterminatePowerSeries X K :=
      fun f ↦ mk (OmegaContinuousSemiring.omegaSup (fun n ↦ (complementFreeEquiv (f n)).1))
    change c * osup (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) =
      osup (fun n ↦ ∑ i ∈ Finset.range (n + 1), c * a i)
    apply complementFreeEquiv.injective; apply Subtype.ext; dsimp only [osup]
    rw [complementFreeEquiv_mul, complementFreeEquiv_mk, complementFreeEquiv_mk,
      cfPart_eq_self_iff.mpr (isComplementFreeSeries_omegaSup _),
      cfPart_eq_self_iff.mpr (isComplementFreeSeries_omegaSup _),
      (funext (complementFreeEquiv_sum_range a) :
        (fun n ↦ (complementFreeEquiv (∑ i ∈ Finset.range (n + 1), a i)).1) = _),
      (funext fun n ↦ by simp [complementFreeEquiv_sum_range] :
        (fun n ↦ (complementFreeEquiv (∑ i ∈ Finset.range (n + 1), c * a i)).1) =
          fun n ↦ ∑ i ∈ Finset.range (n + 1),
            cfPart ((complementFreeEquiv c).1 * (complementFreeEquiv (a i)).1)),
      ← omegaSum_def, ← omegaSum_def, mul_omegaSum, cfPart_omegaSum]
  omegaSum_partition_axiom a p := by
    let osup : (ℕ → DualIndeterminatePowerSeries X K) → DualIndeterminatePowerSeries X K :=
      fun f ↦ mk (OmegaContinuousSemiring.omegaSup (fun n ↦ (complementFreeEquiv (f n)).1))
    change osup (fun k ↦ ∑ j ∈ Finset.range (k + 1), osup fun n ↦
        ∑ i ∈ Finset.range (n + 1), if p i = j then a i else 0) =
      osup (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i)
    apply complementFreeEquiv.injective; apply Subtype.ext; dsimp only [osup]
    rw [complementFreeEquiv_mk, complementFreeEquiv_mk,
      cfPart_eq_self_iff.mpr (isComplementFreeSeries_omegaSup _),
      cfPart_eq_self_iff.mpr (isComplementFreeSeries_omegaSup _)]
    have hL : ∀ k : ℕ, (complementFreeEquiv (∑ j ∈ Finset.range (k + 1),
          mk (OmegaContinuousSemiring.omegaSup (fun n ↦ (complementFreeEquiv
            (∑ i ∈ Finset.range (n + 1), if p i = j then a i else 0)).1)))).1 =
        ∑ j ∈ Finset.range (k + 1), OmegaContinuousSemiring.omegaSup (fun n ↦
          ∑ i ∈ Finset.range (n + 1), if p i = j then (complementFreeEquiv (a i)).1 else 0) := by
      intro k; rw [complementFreeEquiv_sum_range (fun j ↦ mk (OmegaContinuousSemiring.omegaSup
        (fun n ↦ (complementFreeEquiv (∑ i ∈ Finset.range (n + 1),
          if p i = j then a i else 0)).1)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [complementFreeEquiv_mk, cfPart_eq_self_iff.mpr (isComplementFreeSeries_omegaSup _)]
      congr 1; apply funext; intro n
      rw [complementFreeEquiv_sum_range (fun i ↦ if p i = j then a i else 0)]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [funext hL, (funext (complementFreeEquiv_sum_range a) :
      (fun n ↦ (complementFreeEquiv (∑ i ∈ Finset.range (n + 1), a i)).1) = _)]
    exact OmegaContinuousSemiring.omegaSum_partition_axiom (fun i ↦ (complementFreeEquiv (a i)).1) p

theorem mk_isOmegaContinuousHom [OmegaContinuousSemiring K] :
    IsOmegaContinuousHom (mk (X := X) (K := K)) := fun c _ ↦ by
  apply complementFreeEquiv.injective; apply Subtype.ext
  change (complementFreeEquiv (mk (OmegaContinuousSemiring.omegaSup c))).1 =
    (complementFreeEquiv (mk (OmegaContinuousSemiring.omegaSup
      (fun n ↦ (complementFreeEquiv (mk (c n))).1)))).1
  rw [complementFreeEquiv_mk, complementFreeEquiv_mk, cfPart_omegaSup]; simp [cfPart_omegaSup]
end FiniteDual

end ComplementFree
end DualIndeterminatePowerSeries

section ENatUniversal
open OmegaContinuousSemiring
section Lemmas
variable (K : Type*) [CommSemiring K] [OmegaContinuousSemiring K]

private lemma natCast_add_omegaSum_one (m : ℕ) :
    (m : K) + omegaSum (fun _ : ℕ ↦ (1 : K)) = omegaSum (fun _ : ℕ ↦ (1 : K)) := by
  induction m with | zero => simp | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, add_assoc, (omegaSum_succ (fun _ : ℕ ↦ (1 : K))).symm, ih]

private lemma omegaSum_one_add_self :
    omegaSum (fun _ : ℕ ↦ (1 : K)) + omegaSum (fun _ : ℕ ↦ (1 : K)) =
      omegaSum (fun _ : ℕ ↦ (1 : K)) := by
  refine natLe_antisymm ?_ (natLe_add_right _ _); rw [omegaSum_add]; refine omegaSum_le fun n ↦ ?_
  have h1 : ∑ _ ∈ Finset.range (n + 1), ((1 : K) + 1) =
      ∑ _ ∈ Finset.range ((2 * n + 1) + 1), (1 : K) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]; ring
  exact h1 ▸ le_omegaSup (natMonotone_partialSum (fun _ : ℕ ↦ (1 : K))) (2 * n + 1)

private lemma succ_natCast_mul_omegaSum_one (m : ℕ) :
    ((m + 1 : ℕ) : K) * omegaSum (fun _ : ℕ ↦ (1 : K)) = omegaSum (fun _ : ℕ ↦ (1 : K)) := by
  refine natLe_antisymm ?_ ?_
  · rw [mul_omegaSum]; refine omegaSum_le fun n ↦ ?_
    have hk : 1 ≤ (n + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m)
    have h1 : ∑ _ ∈ Finset.range (n + 1), ((m + 1 : ℕ) : K) * 1 =
        ∑ _ ∈ Finset.range (((n + 1) * (m + 1) - 1) + 1), (1 : K) := by
      simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Nat.sub_add_cancel hk, Nat.cast_mul]
    exact h1 ▸ le_omegaSup (natMonotone_partialSum (fun _ : ℕ ↦ (1 : K))) ((n + 1) * (m + 1) - 1)
  · have h1 : natLe (1 : K) ((m + 1 : ℕ) : K) :=
      ⟨(m : K), by rw [Nat.cast_add, Nat.cast_one, add_comm]⟩
    simpa only [one_mul] using h1.mul_right (omegaSum (fun _ : ℕ ↦ (1 : K)))

private lemma omegaSum_one_mul_self :
    omegaSum (fun _ : ℕ ↦ (1 : K)) * omegaSum (fun _ : ℕ ↦ (1 : K)) =
      omegaSum (fun _ : ℕ ↦ (1 : K)) := by
  refine natLe_antisymm ?_ ?_
  · conv_lhs => rw [omegaSum_mul]
    refine omegaSum_le fun n ↦ ?_
    have hconst : ∑ _ ∈ Finset.range (n + 1), (1 : K) * omegaSum (fun _ : ℕ ↦ (1 : K)) =
        omegaSum (fun _ : ℕ ↦ (1 : K)) := by
      induction n with | zero => simp | succ n ih =>
        rw [Finset.sum_range_succ, ih, one_mul, omegaSum_one_add_self]
    rw [hconst]
  · exact by simpa only [one_mul] using
      (natLe_omegaSum (fun _ : ℕ ↦ (1 : K)) 0).mul_right (omegaSum (fun _ : ℕ ↦ (1 : K)))

/-- The canonical and unique `ω`-continuous semiring homomorphism `ℕ∞ →+* K`. -/
@[expose] noncomputable def enatCastHom : ℕ∞ →+* K where
  toFun := ENat.recTopCoe (omegaSum (fun _ : ℕ ↦ (1 : K))) (fun n : ℕ ↦ (n : K))
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    induction x using ENat.recTopCoe with
    | top => induction y using ENat.recTopCoe with
      | top => exact (omegaSum_one_add_self K).symm
      | coe n => rw [top_add]; exact (natCast_add_omegaSum_one K n).symm.trans (add_comm _ _)
    | coe m => induction y using ENat.recTopCoe with
      | top => rw [add_top]; exact (natCast_add_omegaSum_one K m).symm
      | coe n => rw [← ENat.natCast_add]; change ((m + n : ℕ) : K) = (m : K) + (n : K); simp
  map_mul' x y := by
    induction x using ENat.recTopCoe with
    | top => induction y using ENat.recTopCoe with
      | top => exact (omegaSum_one_mul_self K).symm
      | coe n => cases n with | zero => simp | succ k =>
        rw [ENat.top_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
        exact (succ_natCast_mul_omegaSum_one K k).symm.trans (mul_comm _ _)
    | coe m => induction y using ENat.recTopCoe with
      | top => cases m with | zero => simp | succ k =>
        rw [ENat.mul_top (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
        exact (succ_natCast_mul_omegaSum_one K k).symm
      | coe n => rw [← ENat.natCast_mul]; change ((m * n : ℕ) : K) = (m : K) * (n : K); simp

theorem enatCastHom_def : ⇑(enatCastHom K) =
    ENat.recTopCoe (omegaSum (fun _ : ℕ ↦ (1 : K))) (fun n : ℕ ↦ (n : K)) := rfl

@[simp] theorem enatCastHom_natCast (n : ℕ) : enatCastHom K n = (n : K) := rfl

@[simp] theorem enatCastHom_top : enatCastHom K ⊤ = omegaSum (fun _ : ℕ ↦ (1 : K)) := rfl

theorem enatCastHom_isOmegaContinuousHom : IsOmegaContinuousHom (enatCastHom K) := by
  intro c hc; have hmc : Monotone c := natMonotone_iff_monotone.mp hc
  by_cases htop : iSup c < ⊤
  · obtain ⟨k, hk⟩ := ENat.exists_eq_iSup_of_lt_top htop
    rw [PaperLib.ENat.omegaSup_eq_iSup, ← hk]
    exact (omegaSup_eq_of_eventually_eq (PaperLib.RingHom.natMonotone_comp (enatCastHom K) hc)
      ⟨k, fun n hn ↦ congrArg (enatCastHom K)
        ((le_antisymm (le_iSup c n) (hk ▸ hmc hn)).trans hk.symm)⟩).symm
  · have hsup : iSup c = ⊤ := top_le_iff.mp (not_lt.mp htop)
    rw [PaperLib.ENat.omegaSup_eq_iSup, hsup, enatCastHom_top]
    by_cases hex : ∃ k : ℕ, c k = ⊤
    · obtain ⟨k, hk⟩ := hex
      have hterm : ∀ n ≥ k, c n = ⊤ := fun n hn ↦ top_le_iff.mp (hk ▸ hmc hn)
      exact (omegaSup_eq_of_eventually_eq (PaperLib.RingHom.natMonotone_comp (enatCastHom K) hc)
        ⟨k, fun n hn ↦ by dsimp only [Function.comp_def]; rw [hterm n hn, enatCastHom_top]⟩).symm
    · push Not at hex
      have hval : ∀ n : ℕ, ∃ m : ℕ, c n = (m : ℕ∞) := fun n ↦
        let ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hex n); ⟨m, hm.symm⟩
      refine natLe_antisymm ?_ ?_
      · rw [omegaSum_def]; refine omegaSup_le (natMonotone_partialSum _) fun M ↦ ?_
        obtain ⟨n, hn⟩ := lt_iSup_iff.mp (hsup ▸ ENat.natCast_lt_top (M + 1))
        obtain ⟨m, hm⟩ := hval n
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
          (Nat.le_of_lt (by rwa [hm, ENat.natCast_lt_natCast] at hn))
        have hnat : natLe (∑ _ ∈ Finset.range (M + 1), (1 : K)) (enatCastHom K (c n)) := by
          rw [hm, enatCastHom_natCast]; exact ⟨(d : K), by simp [hd]⟩
        exact natLe_trans hnat
          (le_omegaSup (PaperLib.RingHom.natMonotone_comp (enatCastHom K) hc) n)
      · refine omegaSup_le (PaperLib.RingHom.natMonotone_comp (enatCastHom K) hc) fun n ↦ ?_
        obtain ⟨m, hm⟩ := hval n; change natLe (enatCastHom K (c n)) _
        rw [hm, enatCastHom_natCast, omegaSum_def]
        exact natLe_trans ⟨1, by simp⟩
          (le_omegaSup (natMonotone_partialSum (fun _ : ℕ ↦ (1 : K))) m)
end Lemmas

theorem enatCastHom_unique {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
    (φ : ℕ∞ →+* K) (hφ : IsOmegaContinuousHom φ) : φ = enatCastHom K := by
  ext x; induction x using ENat.recTopCoe with
  | top =>
    have htop : (⊤ : ℕ∞) = omegaSum (fun _ : ℕ ↦ (1 : ℕ∞)) := by
      rw [PaperLib.ENat.omegaSum_eq_iSup]; refine eq_comm.mp (top_le_iff.mp ?_)
      rw [← ENat.iSup_natCast]; exact iSup_le fun n ↦ le_iSup_of_le n (by simp)
    conv_lhs => rw [htop, hφ.map_omegaSum]
    rw [enatCastHom_top]; congr 1; ext n; simp
  | coe n => rw [enatCastHom_natCast, map_natCast]

end ENatUniversal

namespace DualIndeterminatePowerSeries
section LiftENat
open OmegaContinuousSemiring
variable {X K : Type*} [Finite X] [CommSemiring K] [OmegaContinuousSemiring K]

/-- Universal `ω`-continuous extension `DualIndeterminatePowerSeries X ℕ∞ →+* K`. -/
@[expose] noncomputable def liftENat (f : X ⊕ X → K) (hf : ∀ p : X, f (.inl p) * f (.inr p) = 0) :
    DualIndeterminatePowerSeries X ℕ∞ →+* K :=
  lift ⟨(MvPowerSeries.evalSeries f).comp (MvPowerSeries.map (enatCastHom K)), fun p ↦ by
    simp [map_mul, hf p]⟩

theorem liftENat_def (f : X ⊕ X → K) (hf : ∀ p : X, f (.inl p) * f (.inr p) = 0) :
    liftENat f hf =
      lift ⟨(MvPowerSeries.evalSeries f).comp (MvPowerSeries.map (enatCastHom K)), fun p ↦ by
        simp [map_mul, hf p]⟩ := rfl

theorem liftENat_mk (f : X ⊕ X → K) (hf : ∀ p : X, f (.inl p) * f (.inr p) = 0)
    (h : MvPowerSeries (X ⊕ X) ℕ∞) :
    liftENat f hf (mk h) = MvPowerSeries.evalSeries f (MvPowerSeries.map (enatCastHom K) h) :=
  lift_mk _ _ h

@[simp] theorem liftENat_mk_X (f : X ⊕ X → K) (hf : ∀ p : X, f (.inl p) * f (.inr p) = 0)
    (s : X ⊕ X) : liftENat f hf (mk (MvPowerSeries.X s)) = f s := by simp [liftENat_mk]

@[simp] theorem liftENat_mk_C (f : X ⊕ X → K) (hf : ∀ p : X, f (.inl p) * f (.inr p) = 0)
    (r : ℕ∞) : liftENat f hf (mk (MvPowerSeries.C r)) = enatCastHom K r := by simp [liftENat_mk]

theorem liftENat_isOmegaContinuousHom (f : X ⊕ X → K)
    (hf : ∀ p : X, f (.inl p) * f (.inr p) = 0) : IsOmegaContinuousHom (liftENat f hf) := by
  intro c hc
  let g : ℕ → MvPowerSeries (X ⊕ X) ℕ∞ := fun n ↦ (complementFreeEquiv (c n)).1
  have hsup : OmegaContinuousSemiring.omegaSup c = mk (OmegaContinuousSemiring.omegaSup g) := rfl
  have hcomp : ((liftENat f hf) ∘ c) = fun n ↦
      (MvPowerSeries.evalSeries f).comp (MvPowerSeries.map (enatCastHom K)) (g n) := by
    ext n; change liftENat f hf (c n) = _
    conv_lhs => rw [← mk_complementFreeEquiv (c n)]
    exact liftENat_mk f hf (g n)
  rw [hsup, liftENat_mk]
  have hcont : IsOmegaContinuousHom
      ((MvPowerSeries.evalSeries f).comp (MvPowerSeries.map (enatCastHom K))) :=
    (MvPowerSeries.evalSeries_isOmegaContinuousHom f).comp
      (MvPowerSeries.map_isOmegaContinuousHom (enatCastHom_isOmegaContinuousHom K))
  exact (hcont g fun n ↦ natLe_iff_complementFree.mp (hc n)).trans (by rw [hcomp]; rfl)

theorem liftENat_unique (f : X ⊕ X → K) (hf : ∀ p : X, f (.inl p) * f (.inr p) = 0)
    (Φ : DualIndeterminatePowerSeries X ℕ∞ →+* K) (hΦ : IsOmegaContinuousHom Φ)
    (hX : ∀ s : X ⊕ X, Φ (mk (MvPowerSeries.X s)) = f s) : Φ = liftENat f hf := by
  ext h
  have hC : Φ.comp (mk.comp MvPowerSeries.C) = enatCastHom K := enatCastHom_unique _
    (hΦ.comp (mk_isOmegaContinuousHom.comp (MvPowerSeries.C_isOmegaContinuousHom)))
  have hmon : ∀ (m : (X ⊕ X) →₀ ℕ) (r : ℕ∞),
      Φ (mk (MvPowerSeries.monomial m r)) = enatCastHom K r * m.prod fun s k ↦ f s ^ k := by
    intro m r; rw [MvPowerSeries.monomial_eq', map_mul, map_mul, Finsupp.prod, map_prod, map_prod]
    have hCr : Φ (mk (MvPowerSeries.C r)) = enatCastHom K r := by
      simpa using DFunLike.congr_fun hC r
    rw [hCr]; congr 1; refine Finset.prod_congr rfl fun s _ ↦ ?_; rw [map_pow, map_pow, hX s]
  change Φ (mk h) = liftENat f hf (mk h)
  conv_lhs => rw [MvPowerSeries.eq_omegaCountSum_monomial h]
  change (Φ.comp mk) (omegaCountSum fun m : (X ⊕ X) →₀ ℕ ↦
      MvPowerSeries.monomial m (MvPowerSeries.coeff m h)) = _
  rw [(hΦ.comp mk_isOmegaContinuousHom).map_omegaCountSum]
  change omegaCountSum (fun m : (X ⊕ X) →₀ ℕ ↦
      Φ (mk (MvPowerSeries.monomial m (MvPowerSeries.coeff m h)))) = _
  simp_rw [hmon]; rw [liftENat_mk, MvPowerSeries.evalSeries_def]; simp

theorem liftENat_existsUnique (f : X ⊕ X → K) (hf : ∀ p : X, f (.inl p) * f (.inr p) = 0) :
    ∃! Φ : DualIndeterminatePowerSeries X ℕ∞ →+* K,
      IsOmegaContinuousHom Φ ∧ ∀ s : X ⊕ X, Φ (mk (MvPowerSeries.X s)) = f s :=
  ⟨liftENat f hf, ⟨liftENat_isOmegaContinuousHom f hf, liftENat_mk_X f hf⟩,
    fun Φ ⟨hΦ, hX⟩ ↦ liftENat_unique f hf Φ hΦ hX⟩
end LiftENat

/-- When `X` is finite and nonempty and `K` is nontrivial, `DualIndeterminatePowerSeries X K`
has nonzero zero divisors (`[X (.inl p)] * [X (.inr p)] = 0`). -/
theorem exists_mul_eq_zero_of_nonempty {X K : Type*} [Finite X] [Nonempty X] [CommSemiring K]
    [Nontrivial K] :
    ∃ a b : DualIndeterminatePowerSeries X K, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  classical
  obtain ⟨p⟩ := ‹Nonempty X›
  refine ⟨mk (MvPowerSeries.X (.inl p)), mk (MvPowerSeries.X (.inr p)), ?_, ?_,
    mk_X_inl_mul_X_inr p⟩
  · intro h
    have hcoeff := congrArg (fun z ↦ MvPowerSeries.coeff (Finsupp.single (Sum.inl p) 1)
      (complementFreeEquiv z).1) h
    simp [isDualComplementFree_single] at hcoeff
  · intro h
    have hcoeff := congrArg (fun z ↦ MvPowerSeries.coeff (Finsupp.single (Sum.inr p) 1)
      (complementFreeEquiv z).1) h
    simp [isDualComplementFree_single] at hcoeff

/-- Negative witness: `DualIndeterminatePowerSeries X ℕ` is not an `OmegaContinuousSemiring`
even for finite `X` (since the constant series embed `ℕ` as a retract). -/
theorem nat_not_omegaContinuousSemiring (X : Type*) [Finite X] :
    ¬ Nonempty (OmegaContinuousSemiring (DualIndeterminatePowerSeries X ℕ)) := by
  rintro ⟨inst⟩
  let _ := inst
  let c : ℕ → DualIndeterminatePowerSeries X ℕ := fun n ↦ mk (MvPowerSeries.C n)
  have hc : NatMonotone c := fun n ↦
    ⟨mk (MvPowerSeries.C 1), by simp [c]⟩
  let S : ℕ := MvPowerSeries.coeff 0 (complementFreeEquiv (OmegaContinuousSemiring.omegaSup c)).1
  have hle : S + 1 ≤ S := by
    have hnat : natLe (c (S + 1)) (OmegaContinuousSemiring.omegaSup c) :=
      OmegaContinuousSemiring.le_omegaSup hc (S + 1)
    have hcoeff := MvPowerSeries.natLe_iff_forall_coeff.mp (natLe_iff_complementFree.mp hnat) 0
    have hlhs : MvPowerSeries.coeff 0 (complementFreeEquiv (c (S + 1))).1 = S + 1 := by
      classical
      dsimp only [c]
      rw [complementFreeEquiv_mk, coeff_cfPart, ite_eq_left (isDualComplementFree_zero X),
        MvPowerSeries.coeff_zero_C]
    rw [hlhs] at hcoeff
    exact natLe_iff_le.mp hcoeff
  exact Nat.not_succ_le_self S hle

end DualIndeterminatePowerSeries
end PaperLib.ContinuousSemiring
