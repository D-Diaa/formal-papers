module

public import PaperLib.Probability.Malliavin.Rademacher.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Rademacher Mehler Coupling, Semigroup, and Resolvent Bounds

Coordinate-refreshing Mehler coupling on the Rademacher sequence space `(ℕ → ℝ, rademacherSeqLaw p)`
paired with independent `Uniform[0, 1]` threshold sequences (`rademacherUnifSeqLaw`), together with
the resulting Mehler semigroup `rademacherMehlerOp` (`T_ρ`), resolvents `rademacherResolvent1`
(`R₁`) and `rademacherResolvent2` (`R₂`), their `L²`/`L⁴` contractions, self-adjointness, spectral
action on Walsh products, and coupled-sum `L²` inequalities.

All theorems rely only on standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.rademacherUnifCoordMeasure`,
  `PaperLib.ProbabilityTheory.rademacherUnifSeqLaw`: uniform `[0, 1]` coordinate and
  infinite-product sequence laws.
* `PaperLib.ProbabilityTheory.rademacherMehlerCoupling`,
  `PaperLib.ProbabilityTheory.rademacherMehlerSwap`: coordinate-refreshing coupling, involutive
  swap, and measure-preservation laws.
* `PaperLib.ProbabilityTheory.rademacherMehlerOp`,
  `PaperLib.ProbabilityTheory.rademacherResolvent1`,
  `PaperLib.ProbabilityTheory.rademacherResolvent2`: Mehler semigroup `T_ρ` and resolvents `R₁`,
  `R₂`.

## Main results

* `PaperLib.ProbabilityTheory.memLp_rademacherMehlerOp_two`,
  `PaperLib.ProbabilityTheory.integral_rademacherMehlerOp_sq_le`,
  `PaperLib.ProbabilityTheory.memLp_rademacherMehlerOp_four`,
  `PaperLib.ProbabilityTheory.integral_rademacherMehlerOp_pow_four_le`,
  `PaperLib.ProbabilityTheory.integral_mul_rademacherMehlerOp`,
  `PaperLib.ProbabilityTheory.rademacherMehlerOp_prod_stdCoord`: `L²`/`L⁴` contractions,
  self-adjointness, and Walsh-product eigenvalue formula.
* `PaperLib.ProbabilityTheory.memLp_rademacherResolvent1_two`,
  `PaperLib.ProbabilityTheory.memLp_rademacherResolvent2_two`,
  `PaperLib.ProbabilityTheory.memLp_rademacherResolvent1_four`,
  `PaperLib.ProbabilityTheory.memLp_rademacherResolvent2_four`,
  `PaperLib.ProbabilityTheory.integral_rademacherResolvent1_pow_four_le`,
  `PaperLib.ProbabilityTheory.integral_rademacherResolvent2_pow_four_le`,
  `PaperLib.ProbabilityTheory.integral_mul_rademacherResolvent1_prod_stdCoord`,
  `PaperLib.ProbabilityTheory.integral_mul_rademacherResolvent2_prod_stdCoord`: resolvent `L²`/`L⁴`
  bounds and Walsh spectral identities.
* `PaperLib.ProbabilityTheory.integral_sq_sum_mul_rademacherMehlerOp_le`,
  `PaperLib.ProbabilityTheory.integral_sq_sum_mul_rademacherResolvent1_le`,
  `PaperLib.ProbabilityTheory.integral_sq_sum_mul_rademacherResolvent2_le`: master coupled-sum `L²`
  bounds.

## References

* P. Eichelsbacher, B. Rednoß, C. Thäle, and G. Zheng, *A simplified second-order Gaussian
  Poincaré inequality in discrete setting with applications*, Ann. Inst. H. Poincaré Probab. Stat.
  59(1), 271–302 (2023).
* K. Krokowski, A. Reichenbachs, and C. Thäle, *Berry–Esseen bounds and multivariate limit
  theorems for functionals of Rademacher sequences*, Ann. Inst. H. Poincaré Probab. Stat. 52(2),
  763–803 (2016).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Uniform `[0, 1]` Sequence Space and Mehler Coordinate-Refreshing Coupling -/

/-- Uniform probability measure on `[0, 1] ⊆ ℝ` given by restricting Lebesgue measure. -/
def rademacherUnifCoordMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rademacherUnifCoordMeasure`. -/
theorem rademacherUnifCoordMeasure_def :
    rademacherUnifCoordMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- `rademacherUnifCoordMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_rademacherUnifCoordMeasure :
    IsProbabilityMeasure rademacherUnifCoordMeasure := by
  constructor
  rw [rademacherUnifCoordMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Cumulative distribution value of `rademacherUnifCoordMeasure` on `(-∞, ρ]` for `ρ ∈ [0, 1]`. -/
theorem rademacherUnifCoordMeasure_Iic {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    rademacherUnifCoordMeasure (Set.Iic ρ) = ENNReal.ofReal ρ := by
  rw [rademacherUnifCoordMeasure_def, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic ρ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 ρ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans hρ.2⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero]

/-- Infinite product measure on `ℕ → ℝ` of independent `Uniform[0, 1]` coordinates. -/
def rademacherUnifSeqLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ ↦ rademacherUnifCoordMeasure)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rademacherUnifSeqLaw`. -/
theorem rademacherUnifSeqLaw_def :
    rademacherUnifSeqLaw = Measure.infinitePi (fun _ ↦ rademacherUnifCoordMeasure) := by rfl

/-- `rademacherUnifSeqLaw` is a probability measure on `ℕ → ℝ`. -/
theorem isProbabilityMeasure_rademacherUnifSeqLaw :
    IsProbabilityMeasure rademacherUnifSeqLaw := by
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  rw [rademacherUnifSeqLaw_def]; infer_instance

/-- Coordinate-refreshing Mehler coupling: keeps `x k` when `u k ≤ ρ` and refreshes to `x' k`
otherwise. -/
def rademacherMehlerCoupling (ρ : ℝ) (x x' u : ℕ → ℝ) (k : ℕ) : ℝ :=
  if u k ≤ ρ then x k else x' k

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rademacherMehlerCoupling`. -/
theorem rademacherMehlerCoupling_def (ρ : ℝ) (x x' u : ℕ → ℝ) :
    rademacherMehlerCoupling ρ x x' u = fun k ↦ if u k ≤ ρ then x k else x' k := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.rademacherMehlerCoupling`. -/
@[simp, grind =]
theorem rademacherMehlerCoupling_apply (ρ : ℝ) (x x' u : ℕ → ℝ) (k : ℕ) :
    rademacherMehlerCoupling ρ x x' u k = if u k ≤ ρ then x k else x' k := by rfl

/-- Joint measurability of `rademacherMehlerCoupling` in `(ρ, x, x', u)`. -/
theorem measurable_rademacherMehlerCoupling :
    Measurable (fun (t : ℝ × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) ↦
      rademacherMehlerCoupling t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hset : MeasurableSet {t : ℝ × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) | t.2.2.2 k ≤ t.1} :=
    measurableSet_le ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp
      measurable_snd))) measurable_fst
  exact Measurable.ite hset
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
    ((measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))

/-- Simultaneous coordinate-refreshing involution on pairs `(x, x')` at threshold `ρ` and
uniform sequence `u`. -/
def rademacherMehlerSwap (ρ : ℝ) (u : ℕ → ℝ) (z : (ℕ → ℝ) × (ℕ → ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (rademacherMehlerCoupling ρ z.1 z.2 u, rademacherMehlerCoupling ρ z.2 z.1 u)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rademacherMehlerSwap`. -/
theorem rademacherMehlerSwap_def (ρ : ℝ) (u : ℕ → ℝ) : rademacherMehlerSwap ρ u =
    fun z ↦ (rademacherMehlerCoupling ρ z.1 z.2 u, rademacherMehlerCoupling ρ z.2 z.1 u) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.rademacherMehlerSwap`. -/
@[simp, grind =]
theorem rademacherMehlerSwap_apply (ρ : ℝ) (u : ℕ → ℝ) (z : (ℕ → ℝ) × (ℕ → ℝ)) :
    rademacherMehlerSwap ρ u z =
      (rademacherMehlerCoupling ρ z.1 z.2 u, rademacherMehlerCoupling ρ z.2 z.1 u) := by rfl

/-- `rademacherMehlerSwap ρ u` is an involution on `(ℕ → ℝ) × (ℕ → ℝ)`. -/
theorem rademacherMehlerSwap_involutive (ρ : ℝ) (u : ℕ → ℝ) :
    Function.Involutive (rademacherMehlerSwap ρ u) := by
  intro ⟨x, x'⟩
  ext k <;> simp only [rademacherMehlerSwap_apply, rademacherMehlerCoupling_apply] <;>
    split_ifs <;> rfl

private lemma measurable_rademacherMehlerCoupling_pair (ρ : ℝ) (u : ℕ → ℝ) :
    Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ rademacherMehlerCoupling ρ z.1 z.2 u) :=
  measurable_rademacherMehlerCoupling.comp
    (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))

private lemma measurable_rademacherMehlerSwap (ρ : ℝ) (u : ℕ → ℝ) :
    Measurable (rademacherMehlerSwap ρ u) :=
  (measurable_rademacherMehlerCoupling_pair ρ u).prodMk
    ((measurable_rademacherMehlerCoupling_pair ρ u).comp measurable_swap)

/-- `rademacherMehlerSwap ρ u` preserves `(rademacherSeqLaw p).prod (rademacherSeqLaw p)`. -/
theorem measurePreserving_rademacherMehlerSwap {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (ρ : ℝ) (u : ℕ → ℝ) :
    MeasurePreserving (rademacherMehlerSwap ρ u)
      ((rademacherSeqLaw p).prod (rademacherSeqLaw p))
      ((rademacherSeqLaw p).prod (rademacherSeqLaw p)) := by
  classical
  have _ := fun k ↦ isProbabilityMeasure_rademacherCoordMeasure_of_mem_Icc (hp k)
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  let μ := rademacherSeqLaw p
  have hmeas : Measurable (rademacherMehlerSwap ρ u) := measurable_rademacherMehlerSwap ρ u
  refine ⟨hmeas, ?_⟩
  let C : Set (Set (ℕ → ℝ)) := squareCylinders (fun _ : ℕ ↦ {s : Set ℝ | MeasurableSet s})
  have hC_gen : MeasurableSpace.generateFrom C = MeasurableSpace.pi := generateFrom_squareCylinders
  have hC_pi : IsPiSystem C :=
    isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      (fun _ ↦ Set.mem_ofPred.mpr MeasurableSet.univ)
  have hunivC : Set.univ ∈ C := by
    dsimp only [C]
    rw [squareCylinders_eq_iUnion_image]
    exact Set.mem_iUnion.mpr
      ⟨∅, fun _ ↦ Set.univ, fun _ _ ↦ Set.mem_ofPred.mpr MeasurableSet.univ, by simp⟩
  have hspan : μ.FiniteSpanningSetsIn C :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ hunivC, fun _ ↦ by simp, Set.iUnion_const _⟩
  symm
  refine Measure.prod_eq_generateFrom hC_gen hC_gen hC_pi hC_pi hspan hspan fun A hA B hB ↦ ?_
  dsimp only [C] at hA hB
  rw [squareCylinders_eq_iUnion_image] at hA hB
  rcases Set.mem_iUnion.mp hA with ⟨s₁, t₁, ht₁, rfl⟩
  rcases Set.mem_iUnion.mp hB with ⟨s₂, t₂, ht₂, rfl⟩
  have hA_meas : MeasurableSet (Set.pi (s₁ : Set ℕ) t₁) :=
    MeasurableSet.pi s₁.countable_toSet fun k _ ↦ ht₁ k (Set.mem_univ k)
  have hB_meas : MeasurableSet (Set.pi (s₂ : Set ℕ) t₂) :=
    MeasurableSet.pi s₂.countable_toSet fun k _ ↦ ht₂ k (Set.mem_univ k)
  rw [Measure.map_apply hmeas (hA_meas.prod hB_meas)]
  let s : Finset ℕ := s₁ ∪ s₂
  let a₁ : ℕ → Set ℝ := fun k ↦ if k ∈ s₁ then t₁ k else Set.univ
  let a₂ : ℕ → Set ℝ := fun k ↦ if k ∈ s₂ then t₂ k else Set.univ
  let b₁ : ℕ → Set ℝ := fun k ↦ if u k ≤ ρ then a₁ k else a₂ k
  let b₂ : ℕ → Set ℝ := fun k ↦ if u k ≤ ρ then a₂ k else a₁ k
  have ha₁_m : ∀ k, MeasurableSet (a₁ k) := fun k ↦ by
    dsimp only [a₁]; split_ifs
    · exact ht₁ k (Set.mem_univ k)
    · exact MeasurableSet.univ
  have ha₂_m : ∀ k, MeasurableSet (a₂ k) := fun k ↦ by
    dsimp only [a₂]; split_ifs
    · exact ht₂ k (Set.mem_univ k)
    · exact MeasurableSet.univ
  have hb₁_m : ∀ k, MeasurableSet (b₁ k) := fun k ↦ by
    dsimp only [b₁]; split_ifs
    · exact ha₁_m k
    · exact ha₂_m k
  have hb₂_m : ∀ k, MeasurableSet (b₂ k) := fun k ↦ by
    dsimp only [b₂]; split_ifs
    · exact ha₂_m k
    · exact ha₁_m k
  have hEqA : Set.pi (s₁ : Set ℕ) t₁ = Set.pi (s : Set ℕ) a₁ := by
    ext x; simp only [Set.mem_pi, Finset.mem_coe, a₁, s, Finset.mem_union]
    refine ⟨fun h k _ ↦ ?_, fun h k hk ↦ by simpa [hk] using h k (Or.inl hk)⟩
    split_ifs with h1
    · exact h k h1
    · trivial
  have hEqB : Set.pi (s₂ : Set ℕ) t₂ = Set.pi (s : Set ℕ) a₂ := by
    ext x; simp only [Set.mem_pi, Finset.mem_coe, a₂, s, Finset.mem_union]
    refine ⟨fun h k _ ↦ ?_, fun h k hk ↦ by simpa [hk] using h k (Or.inr hk)⟩
    split_ifs with h2
    · exact h k h2
    · trivial
  have hpre : rademacherMehlerSwap ρ u ⁻¹' (Set.pi (s₁ : Set ℕ) t₁ ×ˢ Set.pi (s₂ : Set ℕ) t₂) =
      Set.pi (s : Set ℕ) b₁ ×ˢ Set.pi (s : Set ℕ) b₂ := by
    rw [hEqA, hEqB]; ext ⟨x, x'⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe,
      rademacherMehlerSwap_apply, rademacherMehlerCoupling_apply, b₁, b₂]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;>
      (specialize h1 k hk; specialize h2 k hk; split_ifs at h1 h2 ⊢ <;> assumption)
  rw [hpre, Measure.prod_prod, hEqA, hEqB]
  simp only [μ, rademacherSeqLaw_def,
    Measure.infinitePi_pi _ fun k _ ↦ hb₁_m k, Measure.infinitePi_pi _ fun k _ ↦ hb₂_m k,
    Measure.infinitePi_pi _ fun k _ ↦ ha₁_m k, Measure.infinitePi_pi _ fun k _ ↦ ha₂_m k,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp only [b₁, b₂]; split_ifs
  · rfl
  · exact mul_comm _ _

/-- For fixed `ρ` and `u`, `(x, x') ↦ rademacherMehlerCoupling ρ x x' u` preserves
`rademacherSeqLaw p`. -/
theorem measurePreserving_rademacherMehlerCoupling_pair {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (ρ : ℝ) (u : ℕ → ℝ) :
    MeasurePreserving (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ rademacherMehlerCoupling ρ z.1 z.2 u)
      ((rademacherSeqLaw p).prod (rademacherSeqLaw p)) (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  exact (measurePreserving_fst (μ := rademacherSeqLaw p) (ν := rademacherSeqLaw p)).comp
    (measurePreserving_rademacherMehlerSwap hp ρ u)

private lemma measurePreserving_rademacherMehlerSwap_triple {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (ρ : ℝ) :
    MeasurePreserving
      (fun t : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦
        (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2,
          (rademacherMehlerCoupling ρ t.2.1 t.1 t.2.2, t.2.2)))
      ((rademacherSeqLaw p).prod ((rademacherSeqLaw p).prod rademacherUnifSeqLaw))
      ((rademacherSeqLaw p).prod ((rademacherSeqLaw p).prod rademacherUnifSeqLaw)) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  let μ := rademacherSeqLaw p
  let ν := rademacherUnifSeqLaw
  let e : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ≃ᵐ (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
    MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e (μ.prod (μ.prod ν)) (ν.prod (μ.prod μ)) :=
    (Measure.measurePreserving_swap (μ := μ.prod μ) (ν := ν)).comp
      ((measurePreserving_prodAssoc μ μ ν).symm MeasurableEquiv.prodAssoc)
  let g : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
    fun w ↦ (w.1, rademacherMehlerSwap ρ w.1 w.2)
  have hg_meas : Measurable g :=
    measurable_fst.prodMk
      ((measurable_rademacherMehlerCoupling.comp
        (measurable_const.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))).prodMk
       (measurable_rademacherMehlerCoupling.comp
        (measurable_const.prodMk ((measurable_snd.comp measurable_snd).prodMk
          ((measurable_fst.comp measurable_snd).prodMk measurable_fst)))))
  have hg_mp : MeasurePreserving g (ν.prod (μ.prod μ)) (ν.prod (μ.prod μ)) := by
    refine ⟨hg_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hg_meas hs, Measure.prod_apply (hg_meas hs), Measure.prod_apply hs]
    refine lintegral_congr fun u ↦ ?_
    have hsec : Prod.mk u ⁻¹' (g ⁻¹' s) = rademacherMehlerSwap ρ u ⁻¹' (Prod.mk u ⁻¹' s) := rfl
    rw [hsec, ← Measure.map_apply (measurable_rademacherMehlerSwap ρ u)
      (hs.preimage measurable_prodMk_left), (measurePreserving_rademacherMehlerSwap hp ρ u).map_eq]
  have hcomp : (fun t : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦
      (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2,
        (rademacherMehlerCoupling ρ t.2.1 t.1 t.2.2, t.2.2))) = e.symm ∘ g ∘ e := by
    ext ⟨x, x', u⟩ <;> rfl
  rw [hcomp]; exact (he.symm e).comp (hg_mp.comp he)

/-- For fixed `ρ`, `(x, x', u) ↦ rademacherMehlerCoupling ρ x x' u` preserves
`rademacherSeqLaw p`. -/
theorem measurePreserving_rademacherMehlerCoupling {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (ρ : ℝ) :
    MeasurePreserving
      (fun t : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)
      ((rademacherSeqLaw p).prod ((rademacherSeqLaw p).prod rademacherUnifSeqLaw))
      (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  exact (measurePreserving_fst (μ := rademacherSeqLaw p)
      (ν := (rademacherSeqLaw p).prod rademacherUnifSeqLaw)).comp
    (measurePreserving_rademacherMehlerSwap_triple hp ρ)

/-- The full map `(ρ, x, x', u) ↦ rademacherMehlerCoupling ρ x x' u` preserves
`rademacherSeqLaw p`. -/
theorem measurePreserving_rademacherMehlerCoupling_full {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    MeasurePreserving
      (fun t : ℝ × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦
        rademacherMehlerCoupling t.1 t.2.1 t.2.2.1 t.2.2.2)
      (rademacherUnifCoordMeasure.prod
        ((rademacherSeqLaw p).prod ((rademacherSeqLaw p).prod rademacherUnifSeqLaw)))
      (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  refine ⟨measurable_rademacherMehlerCoupling, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_rademacherMehlerCoupling hs,
    Measure.prod_apply (measurable_rademacherMehlerCoupling hs)]
  have hsec (ρ : ℝ) :
      ((rademacherSeqLaw p).prod ((rademacherSeqLaw p).prod rademacherUnifSeqLaw))
        (Prod.mk ρ ⁻¹' ((fun t : ℝ × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦
          rademacherMehlerCoupling t.1 t.2.1 t.2.2.1 t.2.2.2) ⁻¹' s)) =
        rademacherSeqLaw p s := by
    simpa [Set.preimage_preimage] using
      (measurePreserving_rademacherMehlerCoupling hp ρ).measure_preimage hs.nullMeasurableSet
  simp [hsec]

/-! ### 2. Mehler Semigroup Operator `T_ρ` and Resolvents `R₁`, `R₂` -/

/-- Discrete Rademacher Mehler semigroup operator `T_ρ H(x) = E[H(C_ρ(x, X', U))]`. -/
def rademacherMehlerOp (p : ℕ → ℝ) (ρ : ℝ) (H : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∫ y, H (rademacherMehlerCoupling ρ x y.1 y.2) ∂((rademacherSeqLaw p).prod rademacherUnifSeqLaw)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rademacherMehlerOp`. -/
theorem rademacherMehlerOp_def (p : ℕ → ℝ) (ρ : ℝ) (H : (ℕ → ℝ) → ℝ) :
    rademacherMehlerOp p ρ H = fun x ↦
      ∫ y, H (rademacherMehlerCoupling ρ x y.1 y.2)
        ∂((rademacherSeqLaw p).prod rademacherUnifSeqLaw) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.rademacherMehlerOp`. -/
@[simp, grind =]
theorem rademacherMehlerOp_apply (p : ℕ → ℝ) (ρ : ℝ) (H : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherMehlerOp p ρ H x =
      ∫ y, H (rademacherMehlerCoupling ρ x y.1 y.2)
        ∂((rademacherSeqLaw p).prod rademacherUnifSeqLaw) := by rfl

/-- First Mehler resolvent `R₁ H(x) = ∫₀¹ T_ρ H(x) dρ`. -/
def rademacherResolvent1 (p : ℕ → ℝ) (H : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∫ ρ, rademacherMehlerOp p ρ H x ∂rademacherUnifCoordMeasure

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rademacherResolvent1`. -/
theorem rademacherResolvent1_def (p : ℕ → ℝ) (H : (ℕ → ℝ) → ℝ) :
    rademacherResolvent1 p H = fun x ↦
      ∫ ρ, rademacherMehlerOp p ρ H x ∂rademacherUnifCoordMeasure := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.rademacherResolvent1`. -/
@[simp, grind =]
theorem rademacherResolvent1_apply (p : ℕ → ℝ) (H : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherResolvent1 p H x =
      ∫ ρ, rademacherMehlerOp p ρ H x ∂rademacherUnifCoordMeasure := by rfl

/-- Second Mehler resolvent `R₂ H(x) = ∫₀¹ ρ T_ρ H(x) dρ`. -/
def rademacherResolvent2 (p : ℕ → ℝ) (H : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∫ ρ, ρ * rademacherMehlerOp p ρ H x ∂rademacherUnifCoordMeasure

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rademacherResolvent2`. -/
theorem rademacherResolvent2_def (p : ℕ → ℝ) (H : (ℕ → ℝ) → ℝ) :
    rademacherResolvent2 p H = fun x ↦
      ∫ ρ, ρ * rademacherMehlerOp p ρ H x ∂rademacherUnifCoordMeasure := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.rademacherResolvent2`. -/
@[simp, grind =]
theorem rademacherResolvent2_apply (p : ℕ → ℝ) (H : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherResolvent2 p H x =
      ∫ ρ, ρ * rademacherMehlerOp p ρ H x ∂rademacherUnifCoordMeasure := by rfl

/-! ### 3. Core `L²`, `L⁴`, Self-Adjointness, Spectral, and Coupled-Sum Bounds -/

private lemma integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq])]

private lemma memLp_four_iff_integrable_pow_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    MemLp f 4 μ ↔ Integrable (fun x ↦ f x ^ 4) μ := by
  rw [← integrable_norm_rpow_iff hf (by norm_num) (by norm_num)]
  have heq : (fun x ↦ ‖f x‖ ^ (4 : ℝ≥0∞).toReal) = fun x ↦ f x ^ 4 := by
    ext x
    rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [heq]

private lemma memLp_sq_two_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 4 μ) : MemLp (fun x ↦ f x ^ 2) 2 μ :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr
    (((memLp_four_iff_integrable_pow_four hf.aestronglyMeasurable).mp hf).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.pow_apply]; ring))

private lemma memLp_mul_two_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : MemLp (fun x ↦ f x * g x) 2 μ := by
  refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).mpr ?_
  have hf4 := (memLp_four_iff_integrable_pow_four hf.aestronglyMeasurable).mp hf
  have hg4 := (memLp_four_iff_integrable_pow_four hg.aestronglyMeasurable).mp hg
  refine ((hf4.add hg4).div_const 2).mono'
    ((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).pow 2)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply, Pi.mul_apply]
  nlinarith [sq_nonneg (f x ^ 2 - g x ^ 2)]

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  simpa [probReal_univ] using
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ)) hf

private lemma pow_four_integral_le_integral_pow_four {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 4 μ) :
    (∫ x, f x ∂μ) ^ 4 ≤ ∫ x, f x ^ 4 ∂μ := by
  have h2 := sq_integral_le_integral_sq (hf.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  calc (∫ x, f x ∂μ) ^ 4 = ((∫ x, f x ∂μ) ^ 2) ^ 2 := by ring
    _ ≤ (∫ x, f x ^ 2 ∂μ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ ≤ ∫ x, (f x ^ 2) ^ 2 ∂μ := sq_integral_le_integral_sq (memLp_sq_two_of_memLp_four hf)
    _ = ∫ x, f x ^ 4 ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma memLp_integral_prod_right_two {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (fun x ↦ ∫ y, F (x, y) ∂ν) 2 μ := by
  have hmeas := hF.aestronglyMeasurable.integral_prod_right'
  refine (memLp_two_iff_integrable_sq hmeas).mpr
    (hF.integrable_sq.integral_prod_left.mono' (hmeas.pow 2) ?_)
  filter_upwards [hF.aestronglyMeasurable.prodMk_left, hF.integrable_sq.prod_right_ae] with x hm hi
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_integral_le_integral_sq ((memLp_two_iff_integrable_sq hm).mpr hi)

private lemma integral_sq_integral_prod_right_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    ∫ x, (∫ y, F (x, y) ∂ν) ^ 2 ∂μ ≤ ∫ t, F t ^ 2 ∂(μ.prod ν) := by
  calc ∫ x, (∫ y, F (x, y) ∂ν) ^ 2 ∂μ
      ≤ ∫ x, (∫ y, F (x, y) ^ 2 ∂ν) ∂μ := by
        refine integral_mono_ae (memLp_integral_prod_right_two hF).integrable_sq
          hF.integrable_sq.integral_prod_left ?_
        filter_upwards [hF.aestronglyMeasurable.prodMk_left,
          hF.integrable_sq.prod_right_ae] with x hm hi
        exact sq_integral_le_integral_sq ((memLp_two_iff_integrable_sq hm).mpr hi)
    _ = ∫ t, F t ^ 2 ∂(μ.prod ν) := (integral_prod _ hF.integrable_sq).symm

private lemma memLp_integral_prod_right_four {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF : MemLp F 4 (μ.prod ν)) :
    MemLp (fun x ↦ ∫ y, F (x, y) ∂ν) 4 μ := by
  have hmeas := hF.aestronglyMeasurable.integral_prod_right'
  have h4 := (memLp_four_iff_integrable_pow_four hF.aestronglyMeasurable).mp hF
  refine (memLp_four_iff_integrable_pow_four hmeas).mpr
    (h4.integral_prod_left.mono' (hmeas.pow 4) ?_)
  filter_upwards [hF.aestronglyMeasurable.prodMk_left, h4.prod_right_ae] with x hm hi
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_four_integral_le_integral_pow_four ((memLp_four_iff_integrable_pow_four hm).mpr hi)

private lemma integral_pow_four_integral_prod_right_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF : MemLp F 4 (μ.prod ν)) :
    ∫ x, (∫ y, F (x, y) ∂ν) ^ 4 ∂μ ≤ ∫ t, F t ^ 4 ∂(μ.prod ν) := by
  have h4 := (memLp_four_iff_integrable_pow_four hF.aestronglyMeasurable).mp hF
  have hL := (memLp_four_iff_integrable_pow_four
    (memLp_integral_prod_right_four hF).aestronglyMeasurable).mp (memLp_integral_prod_right_four hF)
  calc ∫ x, (∫ y, F (x, y) ∂ν) ^ 4 ∂μ
      ≤ ∫ x, (∫ y, F (x, y) ^ 4 ∂ν) ∂μ := by
        refine integral_mono_ae hL h4.integral_prod_left ?_
        filter_upwards [hF.aestronglyMeasurable.prodMk_left, h4.prod_right_ae] with x hm hi
        exact pow_four_integral_le_integral_pow_four
          ((memLp_four_iff_integrable_pow_four hm).mpr hi)
    _ = ∫ t, F t ^ 4 ∂(μ.prod ν) := (integral_prod _ h4).symm

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hg
  have h1 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  calc ∫ x, f x * g x ∂μ ≤ |∫ x, f x * g x ∂μ| := le_abs_self _
    _ = Real.sqrt ((∫ x, f x * g x ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := Real.sqrt_mul h1 _

private lemma integral_rademacherUnifCoordMeasure_pow (n : ℕ) :
    ∫ ρ, ρ ^ n ∂rademacherUnifCoordMeasure = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  rw [rademacherUnifCoordMeasure_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  simp [one_div]

private lemma ae_mem_Icc_rademacherUnifCoordMeasure :
    ∀ᵐ ρ ∂rademacherUnifCoordMeasure, ρ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rademacherUnifCoordMeasure_def]; exact ae_restrict_mem measurableSet_Icc

private lemma ae_fst_mem_Icc_unifProd {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∀ᵐ z ∂(rademacherUnifCoordMeasure.prod μ), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  exact Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_rademacherUnifCoordMeasure

private lemma memLp_fst_mul_unifProd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} {f : ℝ × α → ℝ} (hf : MemLp f q (rademacherUnifCoordMeasure.prod μ)) :
    MemLp (fun z : ℝ × α ↦ z.1 * f z) q (rademacherUnifCoordMeasure.prod μ) := by
  refine hf.mono (measurable_fst.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_fst_mem_Icc_unifProd μ] with ⟨ρ, x⟩ hρ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hρ.2

private lemma integrable_fst_mul_unifProd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℝ × α → ℝ} (hf : Integrable f (rademacherUnifCoordMeasure.prod μ)) :
    Integrable (fun z : ℝ × α ↦ z.1 * f z) (rademacherUnifCoordMeasure.prod μ) := by
  refine hf.mono (measurable_fst.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_fst_mem_Icc_unifProd μ] with ⟨ρ, x⟩ hρ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hρ.2

private lemma sq_integral_mul_id_rademacherUnifCoordMeasure_le {g : ℝ → ℝ}
    (hg : MemLp g 2 rademacherUnifCoordMeasure) :
    (∫ ρ, ρ * g ρ ∂rademacherUnifCoordMeasure) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ ρ, ρ * g ρ ^ 2 ∂rademacherUnifCoordMeasure := by
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  have ha : MemLp (fun ρ : ℝ ↦ Real.sqrt ρ) 2 rademacherUnifCoordMeasure := by
    refine MemLp.of_bound Real.continuous_sqrt.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ρ)]; exact Real.sqrt_le_one.mpr hρ.2
  have hb : MemLp (fun ρ : ℝ ↦ Real.sqrt ρ * g ρ) 2 rademacherUnifCoordMeasure := by
    refine hg.mono (ha.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg ρ)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr hρ.2)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha hb
  have hlhs : ∫ ρ, Real.sqrt ρ * (Real.sqrt ρ * g ρ) ∂rademacherUnifCoordMeasure =
      ∫ ρ, ρ * g ρ ∂rademacherUnifCoordMeasure :=
    integral_congr_ae (by
      filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
      rw [← mul_assoc, Real.mul_self_sqrt hρ.1])
  have hrhs1 : ∫ ρ, Real.sqrt ρ ^ 2 ∂rademacherUnifCoordMeasure = (1 / 2 : ℝ) := by
    have h1 : ∫ ρ, Real.sqrt ρ ^ 2 ∂rademacherUnifCoordMeasure =
        ∫ ρ, ρ ^ 1 ∂rademacherUnifCoordMeasure :=
      integral_congr_ae (by
        filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
        rw [Real.sq_sqrt hρ.1, pow_one])
    rw [h1, integral_rademacherUnifCoordMeasure_pow 1]; norm_num
  have hrhs2 : ∫ ρ, (Real.sqrt ρ * g ρ) ^ 2 ∂rademacherUnifCoordMeasure =
      ∫ ρ, ρ * g ρ ^ 2 ∂rademacherUnifCoordMeasure :=
    integral_congr_ae (by
      filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
      rw [mul_pow, Real.sq_sqrt hρ.1])
  rwa [hlhs, hrhs1, hrhs2] at hcs

private lemma pow_four_integral_mul_id_rademacherUnifCoordMeasure_le {g : ℝ → ℝ}
    (hg : MemLp g 4 rademacherUnifCoordMeasure) :
    (∫ ρ, ρ * g ρ ∂rademacherUnifCoordMeasure) ^ 4 ≤
      (1 / 8 : ℝ) * ∫ ρ, ρ * g ρ ^ 4 ∂rademacherUnifCoordMeasure := by
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  have h2 := sq_integral_mul_id_rademacherUnifCoordMeasure_le
    (hg.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have h4 := sq_integral_mul_id_rademacherUnifCoordMeasure_le (memLp_sq_two_of_memLp_four hg)
  calc (∫ ρ, ρ * g ρ ∂rademacherUnifCoordMeasure) ^ 4
      = ((∫ ρ, ρ * g ρ ∂rademacherUnifCoordMeasure) ^ 2) ^ 2 := by ring
    _ ≤ ((1 / 2 : ℝ) * ∫ ρ, ρ * g ρ ^ 2 ∂rademacherUnifCoordMeasure) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ = (1 / 4 : ℝ) * (∫ ρ, ρ * g ρ ^ 2 ∂rademacherUnifCoordMeasure) ^ 2 := by ring
    _ ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ∫ ρ, ρ * (g ρ ^ 2) ^ 2 ∂rademacherUnifCoordMeasure) := by
        gcongr
    _ = (1 / 8 : ℝ) * ∫ ρ, ρ * g ρ ^ 4 ∂rademacherUnifCoordMeasure := by
        rw [← mul_assoc]; norm_num; congr 1; funext ρ; ring

/-- `rademacherMehlerOp p ρ` preserves `L²(rademacherSeqLaw p)`. -/
theorem memLp_rademacherMehlerOp_two {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (ρ : ℝ)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 2 (rademacherSeqLaw p)) :
    MemLp (rademacherMehlerOp p ρ H) 2 (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  exact memLp_integral_prod_right_two
    (hH.comp_measurePreserving (measurePreserving_rademacherMehlerCoupling hp ρ))

/-- `L²` contraction of `rademacherMehlerOp p ρ`: `∫ (T_ρ H)² ≤ ∫ H²`. -/
theorem integral_rademacherMehlerOp_sq_le {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (ρ : ℝ)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 2 (rademacherSeqLaw p)) :
    ∫ x, rademacherMehlerOp p ρ H x ^ 2 ∂(rademacherSeqLaw p) ≤
      ∫ x, H x ^ 2 ∂(rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  have hmp := measurePreserving_rademacherMehlerCoupling hp ρ
  calc ∫ x, rademacherMehlerOp p ρ H x ^ 2 ∂(rademacherSeqLaw p)
      ≤ ∫ t, H (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2) ^ 2
          ∂((rademacherSeqLaw p).prod ((rademacherSeqLaw p).prod rademacherUnifSeqLaw)) :=
        integral_sq_integral_prod_right_le (hH.comp_measurePreserving hmp)
    _ = ∫ x, H x ^ 2 ∂(rademacherSeqLaw p) :=
        integral_comp_of_measurePreserving hmp
          (show AEStronglyMeasurable (fun x ↦ H x ^ 2) _ from hH.aestronglyMeasurable.pow 2)

/-- `rademacherMehlerOp p ρ` preserves `L⁴(rademacherSeqLaw p)`. -/
theorem memLp_rademacherMehlerOp_four {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (ρ : ℝ)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 4 (rademacherSeqLaw p)) :
    MemLp (rademacherMehlerOp p ρ H) 4 (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  exact memLp_integral_prod_right_four
    (hH.comp_measurePreserving (measurePreserving_rademacherMehlerCoupling hp ρ))

/-- `L⁴` contraction of `rademacherMehlerOp p ρ`: `∫ (T_ρ H)⁴ ≤ ∫ H⁴`. -/
theorem integral_rademacherMehlerOp_pow_four_le {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (ρ : ℝ)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 4 (rademacherSeqLaw p)) :
    ∫ x, rademacherMehlerOp p ρ H x ^ 4 ∂(rademacherSeqLaw p) ≤
      ∫ x, H x ^ 4 ∂(rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  have hmp := measurePreserving_rademacherMehlerCoupling hp ρ
  calc ∫ x, rademacherMehlerOp p ρ H x ^ 4 ∂(rademacherSeqLaw p)
      ≤ ∫ t, H (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2) ^ 4
          ∂((rademacherSeqLaw p).prod ((rademacherSeqLaw p).prod rademacherUnifSeqLaw)) :=
        integral_pow_four_integral_prod_right_le (hH.comp_measurePreserving hmp)
    _ = ∫ x, H x ^ 4 ∂(rademacherSeqLaw p) :=
        integral_comp_of_measurePreserving hmp
          (show AEStronglyMeasurable (fun x ↦ H x ^ 4) _ from hH.aestronglyMeasurable.pow 4)

/-- Self-adjointness of `rademacherMehlerOp p ρ` in `L²(rademacherSeqLaw p)`. -/
theorem integral_mul_rademacherMehlerOp {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (ρ : ℝ)
    {G H : (ℕ → ℝ) → ℝ} (hG : MemLp G 2 (rademacherSeqLaw p))
    (hH : MemLp H 2 (rademacherSeqLaw p)) :
    ∫ x, G x * rademacherMehlerOp p ρ H x ∂(rademacherSeqLaw p) =
      ∫ x, rademacherMehlerOp p ρ G x * H x ∂(rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  let μ := rademacherSeqLaw p
  let η := μ.prod rademacherUnifSeqLaw
  have hfst : MeasurePreserving (Prod.fst : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℝ) (μ.prod η) μ :=
    measurePreserving_fst
  have hmp := measurePreserving_rademacherMehlerCoupling hp ρ
  have hint1 : Integrable (fun t : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦
      G t.1 * H (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)) (μ.prod η) :=
    (hG.comp_measurePreserving hfst).integrable_mul (hH.comp_measurePreserving hmp)
  have hint2 : Integrable (fun t : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦
      G (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2) * H t.1) (μ.prod η) :=
    (hG.comp_measurePreserving hmp).integrable_mul (hH.comp_measurePreserving hfst)
  have hlhs : ∫ x, G x * rademacherMehlerOp p ρ H x ∂μ =
      ∫ t, G t.1 * H (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2) ∂(μ.prod η) := by
    rw [integral_prod _ hint1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [rademacherMehlerOp_apply, integral_const_mul])
  have hrhs : ∫ x, rademacherMehlerOp p ρ G x * H x ∂μ =
      ∫ t, G (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2) * H t.1 ∂(μ.prod η) := by
    rw [integral_prod _ hint2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [rademacherMehlerOp_apply, integral_mul_const])
  rw [hlhs, hrhs, ← integral_comp_of_measurePreserving
    (measurePreserving_rademacherMehlerSwap_triple hp ρ) hint1.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨x, x', u⟩ ↦ ?_)
  have hinv : rademacherMehlerCoupling ρ (rademacherMehlerCoupling ρ x x' u)
      (rademacherMehlerCoupling ρ x' x u) u = x :=
    congrArg Prod.fst (rademacherMehlerSwap_involutive ρ u (x, x'))
  simp only [hinv]

private lemma abs_rademacherStdCoord_le_of_eq_one_or_neg_one (p : ℕ → ℝ) (k : ℕ) {t : ℝ}
    (ht : t = 1 ∨ t = -1) :
    |(t - p k + (1 - p k)) / (2 * Real.sqrt ((1 - p k) * p k))| ≤
      (1 + |p k| + |1 - p k|) / |2 * Real.sqrt ((1 - p k) * p k)| := by
  rw [abs_div]; gcongr
  have ht1 : |t| = 1 := by rcases ht with rfl | rfl <;> simp
  calc |t - p k + (1 - p k)| ≤ |t - p k| + |1 - p k| := abs_add_le _ _
    _ ≤ |t| + |p k| + |1 - p k| := by gcongr; exact abs_sub _ _
    _ = 1 + |p k| + |1 - p k| := by rw [ht1]

private lemma memLp_prod_rademacherStdCoord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (S : Finset ℕ) (q : ℝ≥0∞) :
    MemLp (fun x ↦ ∏ k ∈ S, rademacherStdCoord p k x) q (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have hmeas : Measurable (fun x : ℕ → ℝ ↦ ∏ k ∈ S, rademacherStdCoord p k x) :=
    Finset.measurable_prod S fun k _ ↦ measurable_rademacherStdCoord p k
  refine MemLp.of_bound hmeas.aestronglyMeasurable
    (∏ k ∈ S, (1 + |p k| + |1 - p k|) / |2 * Real.sqrt ((1 - p k) * p k)|) ?_
  have hae : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k ∈ S, x k = 1 ∨ x k = -1 :=
    (ae_ball_iff S.countable_toSet).mpr fun k _ ↦
      ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hp k
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k hk ↦ by
    rw [rademacherStdCoord_apply]
    exact abs_rademacherStdCoord_le_of_eq_one_or_neg_one p k (hx k hk)

/-- Eigenvalue action of `rademacherMehlerOp p ρ` on finite Walsh products
`∏ k ∈ S, rademacherStdCoord p k`. -/
theorem rademacherMehlerOp_prod_stdCoord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (S : Finset ℕ) (x : ℕ → ℝ) :
    rademacherMehlerOp p ρ (fun y ↦ ∏ k ∈ S, rademacherStdCoord p k y) x =
      ρ ^ S.card * ∏ k ∈ S, rademacherStdCoord p k x := by
  classical
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  let μ := rademacherSeqLaw p
  let ν := rademacherUnifSeqLaw
  let Y := rademacherStdCoord p
  let B : ℕ → ℝ := fun k ↦
    max |Y k x| ((1 + |p k| + |1 - p k|) / |2 * Real.sqrt ((1 - p k) * p k)|)
  have hmeas_prod : Measurable (fun y : (ℕ → ℝ) × (ℕ → ℝ) ↦
      ∏ k ∈ S, Y k (rademacherMehlerCoupling ρ x y.1 y.2)) :=
    Finset.measurable_prod S fun k _ ↦
      (measurable_rademacherStdCoord p k).comp
        (measurable_rademacherMehlerCoupling.comp
          (measurable_const.prodMk (measurable_const.prodMk
            (measurable_fst.prodMk measurable_snd))))
  have hbound : ∀ x' u : ℕ → ℝ, (∀ k ∈ S, x' k = 1 ∨ x' k = -1) →
      ‖∏ k ∈ S, Y k (rademacherMehlerCoupling ρ x x' u)‖ ≤ ∏ k ∈ S, B k := fun x' u hx' ↦ by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k hk ↦ ?_
    dsimp only [Y]
    rw [rademacherStdCoord_apply, rademacherMehlerCoupling_apply]
    split_ifs
    · rw [← rademacherStdCoord_apply]; exact le_max_left _ _
    · exact le_trans (abs_rademacherStdCoord_le_of_eq_one_or_neg_one p k (hx' k hk))
        (le_max_right _ _)
  have hae_μ : ∀ᵐ x' ∂μ, ∀ k ∈ S, x' k = 1 ∨ x' k = -1 :=
    (ae_ball_iff S.countable_toSet).mpr fun k _ ↦
      ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k
  have hint_prod : Integrable (fun y : (ℕ → ℝ) × (ℕ → ℝ) ↦
      ∏ k ∈ S, Y k (rademacherMehlerCoupling ρ x y.1 y.2)) (μ.prod ν) := by
    refine (integrable_const (∏ k ∈ S, B k)).mono' hmeas_prod.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_μ] with ⟨x', u⟩ hx'
    exact hbound x' u hx'
  rw [rademacherMehlerOp_apply, integral_prod_symm _ hint_prod]
  have hinner (u : ℕ → ℝ) :
      ∫ x', (∏ k ∈ S, Y k (rademacherMehlerCoupling ρ x x' u)) ∂μ =
        (Set.pi (S : Set ℕ) (fun _ ↦ Set.Iic ρ)).indicator
          (fun _ ↦ ∏ k ∈ S, Y k x) u := by
    by_cases hu : u ∈ Set.pi (S : Set ℕ) (fun _ ↦ Set.Iic ρ)
    · rw [Set.indicator_of_mem hu]
      have hcongr : (fun x' ↦ ∏ k ∈ S, Y k (rademacherMehlerCoupling ρ x x' u)) =
          fun _ ↦ ∏ k ∈ S, Y k x := funext fun x' ↦
        Finset.prod_congr rfl fun k hk ↦ by
          have huk : u k ≤ ρ := hu k hk
          simp [Y, rademacherStdCoord_apply, rademacherMehlerCoupling_apply, huk]
      rw [hcongr, integral_const, probReal_univ, one_smul]
    · rw [Set.indicator_of_notMem hu]
      simp only [Set.mem_pi, Finset.mem_coe, Set.mem_Iic, not_forall] at hu
      rcases hu with ⟨k, hkS, huk⟩
      have hint_u : Integrable (fun x' ↦
          ∏ j ∈ S, Y j (rademacherMehlerCoupling ρ x x' u)) μ :=
        (integrable_const (∏ j ∈ S, B j)).mono'
          (hmeas_prod.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (hae_μ.mono fun x' hx' ↦ hbound x' u hx')
      rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hint_u]
      have hfac (c : ℝ) (x' : ℕ → ℝ) :
          ∏ j ∈ S, Y j (rademacherMehlerCoupling ρ x (Function.update x' k c) u) =
            ((c - p k + (1 - p k)) / (2 * Real.sqrt ((1 - p k) * p k))) *
              ∏ j ∈ S.erase k, Y j (rademacherMehlerCoupling ρ x x' u) := by
        rw [← Finset.mul_prod_erase S _ hkS]
        congr 1
        · simp [Y, rademacherStdCoord_apply, rademacherMehlerCoupling_apply, huk]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp [Y, rademacherStdCoord_apply, rademacherMehlerCoupling_apply,
            (Finset.mem_erase.mp hj).1]
      simp_rw [hfac, integral_const_mul]; ring
  simp_rw [hinner]
  have hpi_meas : MeasurableSet (Set.pi (S : Set ℕ) (fun _ ↦ Set.Iic ρ)) :=
    MeasurableSet.pi S.countable_toSet fun _ _ ↦ measurableSet_Iic
  rw [integral_indicator_const _ hpi_meas, smul_eq_mul, Measure.real]
  congr 1
  dsimp only [ν]
  rw [rademacherUnifSeqLaw_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Iic]
  simp only [rademacherUnifCoordMeasure_Iic hρ, Finset.prod_const,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.1]

private lemma memLp_rademacherMehlerOp_prod_two {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 2 (rademacherSeqLaw p)) :
    MemLp (fun z : ℝ × (ℕ → ℝ) ↦ rademacherMehlerOp p z.1 H z.2) 2
      (rademacherUnifCoordMeasure.prod (rademacherSeqLaw p)) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  exact memLp_integral_prod_right_two (hH.comp_measurePreserving
    ((measurePreserving_rademacherMehlerCoupling_full hp).comp
      (measurePreserving_prodAssoc rademacherUnifCoordMeasure (rademacherSeqLaw p)
        ((rademacherSeqLaw p).prod rademacherUnifSeqLaw))))

private lemma memLp_rademacherMehlerOp_prod_four {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 4 (rademacherSeqLaw p)) :
    MemLp (fun z : ℝ × (ℕ → ℝ) ↦ rademacherMehlerOp p z.1 H z.2) 4
      (rademacherUnifCoordMeasure.prod (rademacherSeqLaw p)) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  exact memLp_integral_prod_right_four (hH.comp_measurePreserving
    ((measurePreserving_rademacherMehlerCoupling_full hp).comp
      (measurePreserving_prodAssoc rademacherUnifCoordMeasure (rademacherSeqLaw p)
        ((rademacherSeqLaw p).prod rademacherUnifSeqLaw))))

/-- `rademacherResolvent1 p` preserves `L²(rademacherSeqLaw p)`. -/
theorem memLp_rademacherResolvent1_two {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 2 (rademacherSeqLaw p)) :
    MemLp (rademacherResolvent1 p H) 2 (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  exact memLp_integral_prod_right_two
    ((memLp_rademacherMehlerOp_prod_two hp hH).comp_measurePreserving
      Measure.measurePreserving_swap)

/-- `rademacherResolvent2 p` preserves `L²(rademacherSeqLaw p)`. -/
theorem memLp_rademacherResolvent2_two {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 2 (rademacherSeqLaw p)) :
    MemLp (rademacherResolvent2 p H) 2 (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  exact memLp_integral_prod_right_two
    ((memLp_fst_mul_unifProd (memLp_rademacherMehlerOp_prod_two hp hH)).comp_measurePreserving
      Measure.measurePreserving_swap)

/-- `rademacherResolvent1 p` preserves `L⁴(rademacherSeqLaw p)`. -/
theorem memLp_rademacherResolvent1_four {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 4 (rademacherSeqLaw p)) :
    MemLp (rademacherResolvent1 p H) 4 (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  exact memLp_integral_prod_right_four
    ((memLp_rademacherMehlerOp_prod_four hp hH).comp_measurePreserving
      Measure.measurePreserving_swap)

/-- `rademacherResolvent2 p` preserves `L⁴(rademacherSeqLaw p)`. -/
theorem memLp_rademacherResolvent2_four {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 4 (rademacherSeqLaw p)) :
    MemLp (rademacherResolvent2 p H) 4 (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  exact memLp_integral_prod_right_four
    ((memLp_fst_mul_unifProd (memLp_rademacherMehlerOp_prod_four hp hH)).comp_measurePreserving
      Measure.measurePreserving_swap)

/-- `L⁴` contraction of `rademacherResolvent1 p`: `∫ (R₁ H)⁴ ≤ ∫ H⁴`. -/
theorem integral_rademacherResolvent1_pow_four_le {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 4 (rademacherSeqLaw p)) :
    ∫ x, rademacherResolvent1 p H x ^ 4 ∂(rademacherSeqLaw p) ≤
      ∫ x, H x ^ 4 ∂(rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  let μ := rademacherSeqLaw p
  let lam := rademacherUnifCoordMeasure
  have hprod := memLp_rademacherMehlerOp_prod_four hp hH
  have h4 := (memLp_four_iff_integrable_pow_four hprod.aestronglyMeasurable).mp hprod
  calc ∫ x, rademacherResolvent1 p H x ^ 4 ∂μ
      ≤ ∫ z, rademacherMehlerOp p z.2 H z.1 ^ 4 ∂(μ.prod lam) :=
        integral_pow_four_integral_prod_right_le
          (hprod.comp_measurePreserving Measure.measurePreserving_swap)
    _ = ∫ z, rademacherMehlerOp p z.1 H z.2 ^ 4 ∂(lam.prod μ) :=
        integral_comp_of_measurePreserving (Measure.measurePreserving_swap (μ := μ) (ν := lam))
          h4.aestronglyMeasurable
    _ = ∫ ρ, (∫ x, rademacherMehlerOp p ρ H x ^ 4 ∂μ) ∂lam := integral_prod _ h4
    _ ≤ ∫ _ρ, (∫ x, H x ^ 4 ∂μ) ∂lam :=
        integral_mono h4.integral_prod_left (integrable_const _) fun ρ ↦
          integral_rademacherMehlerOp_pow_four_le hp ρ hH
    _ = ∫ x, H x ^ 4 ∂μ := by simp [probReal_univ]

/-- Sharp `L⁴` bound for `rademacherResolvent2 p`: `∫ (R₂ H)⁴ ≤ (1 / 16) ∫ H⁴`. -/
theorem integral_rademacherResolvent2_pow_four_le {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 4 (rademacherSeqLaw p)) :
    ∫ x, rademacherResolvent2 p H x ^ 4 ∂(rademacherSeqLaw p) ≤
      (1 / 16 : ℝ) * ∫ x, H x ^ 4 ∂(rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  let μ := rademacherSeqLaw p
  let lam := rademacherUnifCoordMeasure
  have hprod := memLp_rademacherMehlerOp_prod_four hp hH
  have h4 := (memLp_four_iff_integrable_pow_four hprod.aestronglyMeasurable).mp hprod
  have hwt := integrable_fst_mul_unifProd h4
  have hR2 := (memLp_four_iff_integrable_pow_four
    (memLp_rademacherResolvent2_four hp hH).aestronglyMeasurable).mp
    (memLp_rademacherResolvent2_four hp hH)
  have h1 : ∫ x, rademacherResolvent2 p H x ^ 4 ∂μ ≤
      ∫ x, (1 / 8 : ℝ) * (∫ ρ, ρ * rademacherMehlerOp p ρ H x ^ 4 ∂lam) ∂μ := by
    refine integral_mono_ae hR2 (hwt.integral_prod_right.const_mul (1 / 8 : ℝ)) ?_
    filter_upwards [hprod.aestronglyMeasurable.prodMk_right, h4.prod_left_ae] with x hxm hxi
    rw [rademacherResolvent2_apply]
    exact pow_four_integral_mul_id_rademacherUnifCoordMeasure_le
      ((memLp_four_iff_integrable_pow_four hxm).mpr hxi)
  have h2 : ∫ ρ, (∫ x, ρ * rademacherMehlerOp p ρ H x ^ 4 ∂μ) ∂lam ≤
      ∫ ρ, ρ * (∫ x, H x ^ 4 ∂μ) ∂lam := by
    have hint_rhs : Integrable (fun ρ : ℝ ↦ ρ * ∫ x, H x ^ 4 ∂μ) lam := by
      refine (integrable_const |∫ x, H x ^ 4 ∂μ|).mono'
        (measurable_id.aestronglyMeasurable.mul_const _) ?_
      filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hρ.2
    refine integral_mono_ae hwt.integral_prod_left hint_rhs ?_
    filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_rademacherMehlerOp_pow_four_le hp ρ hH) hρ.1
  have hρ1 : ∫ ρ, ρ ∂lam = (1 / 2 : ℝ) := by
    simpa [pow_one] using integral_rademacherUnifCoordMeasure_pow 1
  calc ∫ x, rademacherResolvent2 p H x ^ 4 ∂μ
      ≤ ∫ x, (1 / 8 : ℝ) * (∫ ρ, ρ * rademacherMehlerOp p ρ H x ^ 4 ∂lam) ∂μ := h1
    _ = (1 / 8 : ℝ) * ∫ x, (∫ ρ, ρ * rademacherMehlerOp p ρ H x ^ 4 ∂lam) ∂μ :=
        integral_const_mul _ _
    _ = (1 / 8 : ℝ) * ∫ ρ, (∫ x, ρ * rademacherMehlerOp p ρ H x ^ 4 ∂μ) ∂lam := by
        rw [← integral_integral_swap hwt]
    _ ≤ (1 / 8 : ℝ) * ∫ ρ, ρ * (∫ x, H x ^ 4 ∂μ) ∂lam := by gcongr
    _ = (1 / 8 : ℝ) * ((∫ ρ, ρ ∂lam) * ∫ x, H x ^ 4 ∂μ) := by rw [integral_mul_const]
    _ = (1 / 16 : ℝ) * ∫ x, H x ^ 4 ∂μ := by rw [hρ1]; ring

/-- Spectral pairing of `rademacherResolvent1 p H` with a Walsh product
`∏ k ∈ S, rademacherStdCoord p k`. -/
theorem integral_mul_rademacherResolvent1_prod_stdCoord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (S : Finset ℕ) {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 2 (rademacherSeqLaw p)) :
    ∫ x, (∏ k ∈ S, rademacherStdCoord p k x) * rademacherResolvent1 p H x ∂(rademacherSeqLaw p) =
      ((S.card + 1 : ℕ) : ℝ)⁻¹ *
        ∫ x, (∏ k ∈ S, rademacherStdCoord p k x) * H x ∂(rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  let μ := rademacherSeqLaw p
  let lam := rademacherUnifCoordMeasure
  let W : (ℕ → ℝ) → ℝ := fun x ↦ ∏ k ∈ S, rademacherStdCoord p k x
  have hW : MemLp W 2 μ := memLp_prod_rademacherStdCoord hpIcc S 2
  have hint : Integrable (fun z : ℝ × (ℕ → ℝ) ↦ W z.2 * rademacherMehlerOp p z.1 H z.2)
      (lam.prod μ) :=
    (hW.comp_measurePreserving measurePreserving_snd).integrable_mul
      (memLp_rademacherMehlerOp_prod_two hpIcc hH)
  have h1 : ∫ x, W x * rademacherResolvent1 p H x ∂μ =
      ∫ x, (∫ ρ, W x * rademacherMehlerOp p ρ H x ∂lam) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [rademacherResolvent1_apply, integral_const_mul])
  rw [h1, ← integral_integral_swap hint]
  have h2 : ∫ ρ, (∫ x, W x * rademacherMehlerOp p ρ H x ∂μ) ∂lam =
      ∫ ρ, ρ ^ S.card * (∫ x, W x * H x ∂μ) ∂lam := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
    rw [integral_mul_rademacherMehlerOp hpIcc ρ hW hH, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [rademacherMehlerOp_prod_stdCoord hp hρ S x, mul_assoc])
  rw [h2, integral_mul_const, integral_rademacherUnifCoordMeasure_pow S.card]

/-- Spectral pairing of `rademacherResolvent2 p H` with a Walsh product
`∏ k ∈ S, rademacherStdCoord p k`. -/
theorem integral_mul_rademacherResolvent2_prod_stdCoord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (S : Finset ℕ) {H : (ℕ → ℝ) → ℝ} (hH : MemLp H 2 (rademacherSeqLaw p)) :
    ∫ x, (∏ k ∈ S, rademacherStdCoord p k x) * rademacherResolvent2 p H x ∂(rademacherSeqLaw p) =
      ((S.card + 2 : ℕ) : ℝ)⁻¹ *
        ∫ x, (∏ k ∈ S, rademacherStdCoord p k x) * H x ∂(rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  let μ := rademacherSeqLaw p
  let lam := rademacherUnifCoordMeasure
  let W : (ℕ → ℝ) → ℝ := fun x ↦ ∏ k ∈ S, rademacherStdCoord p k x
  have hW : MemLp W 2 μ := memLp_prod_rademacherStdCoord hpIcc S 2
  have hint : Integrable (fun z : ℝ × (ℕ → ℝ) ↦ W z.2 * (z.1 * rademacherMehlerOp p z.1 H z.2))
      (lam.prod μ) :=
    (hW.comp_measurePreserving measurePreserving_snd).integrable_mul
      (memLp_fst_mul_unifProd (memLp_rademacherMehlerOp_prod_two hpIcc hH))
  have h1 : ∫ x, W x * rademacherResolvent2 p H x ∂μ =
      ∫ x, (∫ ρ, W x * (ρ * rademacherMehlerOp p ρ H x) ∂lam) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [rademacherResolvent2_apply, integral_const_mul])
  rw [h1, ← integral_integral_swap hint]
  have h2 : ∫ ρ, (∫ x, W x * (ρ * rademacherMehlerOp p ρ H x) ∂μ) ∂lam =
      ∫ ρ, ρ ^ (S.card + 1) * (∫ x, W x * H x ∂μ) ∂lam := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
    have hpull : ∫ x, W x * (ρ * rademacherMehlerOp p ρ H x) ∂μ =
        ρ * ∫ x, W x * rademacherMehlerOp p ρ H x ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hpull, integral_mul_rademacherMehlerOp hpIcc ρ hW hH, ← integral_const_mul,
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [rademacherMehlerOp_prod_stdCoord hp hρ S x, pow_succ']; ring)
  rw [h2, integral_mul_const, integral_rademacherUnifCoordMeasure_pow (S.card + 1)]

/-- Master coupled-sum `L²` bound for `rademacherMehlerOp p ρ`. -/
theorem integral_sq_sum_mul_rademacherMehlerOp_le {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (ρ : ℝ) (s : Finset ℕ) {U V : ℕ → (ℕ → ℝ) → ℝ}
    (hU : ∀ j ∈ s, MemLp (U j) 4 (rademacherSeqLaw p))
    (hV : ∀ j ∈ s, MemLp (V j) 4 (rademacherSeqLaw p)) :
    ∫ x, (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂(rademacherSeqLaw p) ≤
      ∑ j ∈ s, ∑ k ∈ s,
        Real.sqrt (∫ x, U j x ^ 2 * U k x ^ 2 ∂(rademacherSeqLaw p)) *
          Real.sqrt (∫ x, V j x ^ 2 * V k x ^ 2 ∂(rademacherSeqLaw p)) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifSeqLaw
  let μ := rademacherSeqLaw p
  let η := μ.prod rademacherUnifSeqLaw
  have hfst : MeasurePreserving (Prod.fst : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℝ) (μ.prod η) μ :=
    measurePreserving_fst
  have hmp := measurePreserving_rademacherMehlerCoupling hp ρ
  have hU_p : ∀ j ∈ s, MemLp (fun t : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦ U j t.1) 4 (μ.prod η) :=
    fun j hj ↦ (hU j hj).comp_measurePreserving hfst
  have hV_p : ∀ j ∈ s, MemLp (fun t : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦
      V j (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)) 4 (μ.prod η) :=
    fun j hj ↦ (hV j hj).comp_measurePreserving hmp
  have hsum_m : MemLp (fun t : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦
      ∑ j ∈ s, U j t.1 * V j (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)) 2 (μ.prod η) :=
    memLp_finsetSum s fun j hj ↦ memLp_mul_two_of_memLp_four (hU_p j hj) (hV_p j hj)
  have hV_ae : ∀ᵐ x ∂μ, ∀ j ∈ s,
      Integrable (fun y : (ℕ → ℝ) × (ℕ → ℝ) ↦ V j (rademacherMehlerCoupling ρ x y.1 y.2)) η :=
    (ae_ball_iff s.countable_toSet).mpr fun j hj ↦
      ((hV_p j hj).integrable (by norm_num)).prod_right_ae
  have hlhs_m : MemLp (fun x ↦ ∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) 2 μ :=
    memLp_finsetSum s fun j hj ↦
      memLp_mul_two_of_memLp_four (hU j hj) (memLp_rademacherMehlerOp_four hp ρ (hV j hj))
  have hstep1 : ∫ x, (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂μ ≤
      ∫ x, (∫ y, (∑ j ∈ s, U j x * V j (rademacherMehlerCoupling ρ x y.1 y.2)) ^ 2 ∂η) ∂μ := by
    refine integral_mono_ae hlhs_m.integrable_sq hsum_m.integrable_sq.integral_prod_left ?_
    filter_upwards [hV_ae, hsum_m.aestronglyMeasurable.prodMk_left,
      hsum_m.integrable_sq.prod_right_ae] with x hVx hxm hxi
    have hrew : ∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x =
        ∫ y, (∑ j ∈ s, U j x * V j (rademacherMehlerCoupling ρ x y.1 y.2)) ∂η := by
      rw [integral_finsetSum s fun j hj ↦ (hVx j hj).const_mul (U j x)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [rademacherMehlerOp_apply, integral_const_mul]
    rw [hrew]; exact sq_integral_le_integral_sq ((memLp_two_iff_integrable_sq hxm).mpr hxi)
  have hpair : ∀ j ∈ s, ∀ k ∈ s,
      Integrable (fun t : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦
        (U j t.1 * U k t.1) *
          (V j (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2) *
            V k (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2))) (μ.prod η) :=
    fun j hj k hk ↦
      (memLp_mul_two_of_memLp_four (hU_p j hj) (hU_p k hk)).integrable_mul
        (memLp_mul_two_of_memLp_four (hV_p j hj) (hV_p k hk))
  have hexpand : ∫ t, (∑ j ∈ s, U j t.1 * V j (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)) ^ 2
      ∂(μ.prod η) =
      ∑ j ∈ s, ∑ k ∈ s, ∫ t, (U j t.1 * U k t.1) *
        (V j (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2) *
          V k (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)) ∂(μ.prod η) := by
    have hpt : (fun t : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) ↦
        (∑ j ∈ s, U j t.1 * V j (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)) ^ 2) =
        fun t ↦ ∑ j ∈ s, ∑ k ∈ s, (U j t.1 * U k t.1) *
          (V j (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2) *
            V k (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)) := by
      ext t; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpt, integral_finsetSum s fun j hj ↦
      integrable_finsetSum s fun k hk ↦ hpair j hj k hk]
    exact Finset.sum_congr rfl fun j hj ↦ integral_finsetSum s fun k hk ↦ hpair j hj k hk
  calc ∫ x, (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂μ
      ≤ ∫ x, (∫ y, (∑ j ∈ s, U j x * V j (rademacherMehlerCoupling ρ x y.1 y.2)) ^ 2 ∂η) ∂μ :=
        hstep1
    _ = ∫ t, (∑ j ∈ s, U j t.1 * V j (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)) ^ 2
        ∂(μ.prod η) := (integral_prod _ hsum_m.integrable_sq).symm
    _ = ∑ j ∈ s, ∑ k ∈ s, ∫ t, (U j t.1 * U k t.1) *
        (V j (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2) *
          V k (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)) ∂(μ.prod η) := hexpand
    _ ≤ ∑ j ∈ s, ∑ k ∈ s,
        Real.sqrt (∫ x, U j x ^ 2 * U k x ^ 2 ∂μ) *
          Real.sqrt (∫ x, V j x ^ 2 * V k x ^ 2 ∂μ) := by
      refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
      have hcs := integral_mul_le_sqrt_mul_sqrt
        (memLp_mul_two_of_memLp_four (hU_p j hj) (hU_p k hk))
        (memLp_mul_two_of_memLp_four (hV_p j hj) (hV_p k hk))
      have hU_eq : ∫ t, (U j t.1 * U k t.1) ^ 2 ∂(μ.prod η) = ∫ x, U j x ^ 2 * U k x ^ 2 ∂μ := by
        simpa [mul_pow] using integral_comp_of_measurePreserving hfst
          (show AEStronglyMeasurable (fun x ↦ (U j x * U k x) ^ 2) μ from
            ((hU j hj).aestronglyMeasurable.mul (hU k hk).aestronglyMeasurable).pow 2)
      have hV_eq : ∫ t, (V j (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2) *
          V k (rademacherMehlerCoupling ρ t.1 t.2.1 t.2.2)) ^ 2 ∂(μ.prod η) =
          ∫ x, V j x ^ 2 * V k x ^ 2 ∂μ := by
        simpa [mul_pow] using integral_comp_of_measurePreserving hmp
          (show AEStronglyMeasurable (fun x ↦ (V j x * V k x) ^ 2) μ from
            ((hV j hj).aestronglyMeasurable.mul (hV k hk).aestronglyMeasurable).pow 2)
      rwa [hU_eq, hV_eq] at hcs

/-- Master coupled-sum `L²` bound for `rademacherResolvent1 p`. -/
theorem integral_sq_sum_mul_rademacherResolvent1_le {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (s : Finset ℕ) {U V : ℕ → (ℕ → ℝ) → ℝ}
    (hU : ∀ j ∈ s, MemLp (U j) 4 (rademacherSeqLaw p))
    (hV : ∀ j ∈ s, MemLp (V j) 4 (rademacherSeqLaw p)) :
    ∫ x, (∑ j ∈ s, U j x * rademacherResolvent1 p (V j) x) ^ 2 ∂(rademacherSeqLaw p) ≤
      ∑ j ∈ s, ∑ k ∈ s,
        Real.sqrt (∫ x, U j x ^ 2 * U k x ^ 2 ∂(rademacherSeqLaw p)) *
          Real.sqrt (∫ x, V j x ^ 2 * V k x ^ 2 ∂(rademacherSeqLaw p)) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  let μ := rademacherSeqLaw p
  let lam := rademacherUnifCoordMeasure
  have hsum_m : MemLp (fun z : ℝ × (ℕ → ℝ) ↦
      ∑ j ∈ s, U j z.2 * rademacherMehlerOp p z.1 (V j) z.2) 2 (lam.prod μ) :=
    memLp_finsetSum s fun j hj ↦ memLp_mul_two_of_memLp_four
      ((hU j hj).comp_measurePreserving measurePreserving_snd)
      (memLp_rademacherMehlerOp_prod_four hp (hV j hj))
  have hTV_ae : ∀ᵐ x ∂μ, ∀ j ∈ s, Integrable (fun ρ : ℝ ↦ rademacherMehlerOp p ρ (V j) x) lam :=
    (ae_ball_iff s.countable_toSet).mpr fun j hj ↦
      ((memLp_rademacherMehlerOp_prod_four hp (hV j hj)).integrable (by norm_num)).prod_left_ae
  have hlhs_m : MemLp (fun x ↦ ∑ j ∈ s, U j x * rademacherResolvent1 p (V j) x) 2 μ :=
    memLp_finsetSum s fun j hj ↦
      memLp_mul_two_of_memLp_four (hU j hj) (memLp_rademacherResolvent1_four hp (hV j hj))
  have hstep1 : ∫ x, (∑ j ∈ s, U j x * rademacherResolvent1 p (V j) x) ^ 2 ∂μ ≤
      ∫ x, (∫ ρ, (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂lam) ∂μ := by
    refine integral_mono_ae hlhs_m.integrable_sq hsum_m.integrable_sq.integral_prod_right ?_
    filter_upwards [hTV_ae, hsum_m.aestronglyMeasurable.prodMk_right,
      hsum_m.integrable_sq.prod_left_ae] with x hVx hxm hxi
    have hrew : ∑ j ∈ s, U j x * rademacherResolvent1 p (V j) x =
        ∫ ρ, (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ∂lam := by
      rw [integral_finsetSum s fun j hj ↦ (hVx j hj).const_mul (U j x)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [rademacherResolvent1_apply, integral_const_mul]
    rw [hrew]; exact sq_integral_le_integral_sq ((memLp_two_iff_integrable_sq hxm).mpr hxi)
  calc ∫ x, (∑ j ∈ s, U j x * rademacherResolvent1 p (V j) x) ^ 2 ∂μ
      ≤ ∫ x, (∫ ρ, (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂lam) ∂μ := hstep1
    _ = ∫ ρ, (∫ x, (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂μ) ∂lam :=
        (integral_integral_swap hsum_m.integrable_sq).symm
    _ ≤ ∫ _ρ, (∑ j ∈ s, ∑ k ∈ s,
          Real.sqrt (∫ x, U j x ^ 2 * U k x ^ 2 ∂μ) *
            Real.sqrt (∫ x, V j x ^ 2 * V k x ^ 2 ∂μ)) ∂lam :=
        integral_mono hsum_m.integrable_sq.integral_prod_left (integrable_const _) fun ρ ↦
          integral_sq_sum_mul_rademacherMehlerOp_le hp ρ s hU hV
    _ = ∑ j ∈ s, ∑ k ∈ s,
          Real.sqrt (∫ x, U j x ^ 2 * U k x ^ 2 ∂μ) *
            Real.sqrt (∫ x, V j x ^ 2 * V k x ^ 2 ∂μ) := by simp [probReal_univ]

/-- Master coupled-sum `L²` bound for `rademacherResolvent2 p`. -/
theorem integral_sq_sum_mul_rademacherResolvent2_le {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (s : Finset ℕ) {U V : ℕ → (ℕ → ℝ) → ℝ}
    (hU : ∀ j ∈ s, MemLp (U j) 4 (rademacherSeqLaw p))
    (hV : ∀ j ∈ s, MemLp (V j) 4 (rademacherSeqLaw p)) :
    ∫ x, (∑ j ∈ s, U j x * rademacherResolvent2 p (V j) x) ^ 2 ∂(rademacherSeqLaw p) ≤
      (1 / 4 : ℝ) * ∑ j ∈ s, ∑ k ∈ s,
        Real.sqrt (∫ x, U j x ^ 2 * U k x ^ 2 ∂(rademacherSeqLaw p)) *
          Real.sqrt (∫ x, V j x ^ 2 * V k x ^ 2 ∂(rademacherSeqLaw p)) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have _ := isProbabilityMeasure_rademacherUnifCoordMeasure
  let μ := rademacherSeqLaw p
  let lam := rademacherUnifCoordMeasure
  let C : ℝ := ∑ j ∈ s, ∑ k ∈ s,
    Real.sqrt (∫ x, U j x ^ 2 * U k x ^ 2 ∂μ) * Real.sqrt (∫ x, V j x ^ 2 * V k x ^ 2 ∂μ)
  have hsum_m : MemLp (fun z : ℝ × (ℕ → ℝ) ↦
      ∑ j ∈ s, U j z.2 * rademacherMehlerOp p z.1 (V j) z.2) 2 (lam.prod μ) :=
    memLp_finsetSum s fun j hj ↦ memLp_mul_two_of_memLp_four
      ((hU j hj).comp_measurePreserving measurePreserving_snd)
      (memLp_rademacherMehlerOp_prod_four hp (hV j hj))
  have hwt := integrable_fst_mul_unifProd hsum_m.integrable_sq
  have hTV_ae : ∀ᵐ x ∂μ, ∀ j ∈ s,
      Integrable (fun ρ : ℝ ↦ ρ * rademacherMehlerOp p ρ (V j) x) lam :=
    (ae_ball_iff s.countable_toSet).mpr fun j hj ↦
      ((memLp_fst_mul_unifProd (memLp_rademacherMehlerOp_prod_four hp (hV j hj))).integrable
        (by norm_num)).prod_left_ae
  have hlhs_m : MemLp (fun x ↦ ∑ j ∈ s, U j x * rademacherResolvent2 p (V j) x) 2 μ :=
    memLp_finsetSum s fun j hj ↦
      memLp_mul_two_of_memLp_four (hU j hj) (memLp_rademacherResolvent2_four hp (hV j hj))
  have hstep1 : ∫ x, (∑ j ∈ s, U j x * rademacherResolvent2 p (V j) x) ^ 2 ∂μ ≤
      ∫ x, (1 / 2 : ℝ) *
        (∫ ρ, ρ * (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂lam) ∂μ := by
    refine integral_mono_ae hlhs_m.integrable_sq
      (hwt.integral_prod_right.const_mul (1 / 2 : ℝ)) ?_
    filter_upwards [hTV_ae, hsum_m.aestronglyMeasurable.prodMk_right,
      hsum_m.integrable_sq.prod_left_ae] with x hVx hxm hxi
    have hrew : ∑ j ∈ s, U j x * rademacherResolvent2 p (V j) x =
        ∫ ρ, ρ * (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ∂lam := by
      have h1 : (fun ρ : ℝ ↦ ρ * ∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) =
          fun ρ ↦ ∑ j ∈ s, U j x * (ρ * rademacherMehlerOp p ρ (V j) x) := by
        ext ρ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, integral_finsetSum s fun j hj ↦ (hVx j hj).const_mul (U j x)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [rademacherResolvent2_apply, integral_const_mul]
    rw [hrew]
    exact sq_integral_mul_id_rademacherUnifCoordMeasure_le
      ((memLp_two_iff_integrable_sq hxm).mpr hxi)
  have hstep2 : ∫ ρ, (∫ x, ρ * (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂μ) ∂lam ≤
      ∫ ρ, ρ * C ∂lam := by
    have hint_rhs : Integrable (fun ρ : ℝ ↦ ρ * C) lam := by
      refine (integrable_const |C|).mono' (measurable_id.aestronglyMeasurable.mul_const C) ?_
      filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hρ.2
    refine integral_mono_ae hwt.integral_prod_left hint_rhs ?_
    filter_upwards [ae_mem_Icc_rademacherUnifCoordMeasure] with ρ hρ
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_sq_sum_mul_rademacherMehlerOp_le hp ρ s hU hV) hρ.1
  have hρ1 : ∫ ρ, ρ ∂lam = (1 / 2 : ℝ) := by
    simpa [pow_one] using integral_rademacherUnifCoordMeasure_pow 1
  calc ∫ x, (∑ j ∈ s, U j x * rademacherResolvent2 p (V j) x) ^ 2 ∂μ
      ≤ ∫ x, (1 / 2 : ℝ) *
          (∫ ρ, ρ * (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂lam) ∂μ := hstep1
    _ = (1 / 2 : ℝ) *
          ∫ x, (∫ ρ, ρ * (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂lam) ∂μ :=
        integral_const_mul _ _
    _ = (1 / 2 : ℝ) *
          ∫ ρ, (∫ x, ρ * (∑ j ∈ s, U j x * rademacherMehlerOp p ρ (V j) x) ^ 2 ∂μ) ∂lam := by
        rw [← integral_integral_swap hwt]
    _ ≤ (1 / 2 : ℝ) * ∫ ρ, ρ * C ∂lam := by gcongr
    _ = (1 / 2 : ℝ) * ((∫ ρ, ρ ∂lam) * C) := by rw [integral_mul_const]
    _ = (1 / 4 : ℝ) * C := by rw [hρ1]; ring

end PaperLib.ProbabilityTheory
