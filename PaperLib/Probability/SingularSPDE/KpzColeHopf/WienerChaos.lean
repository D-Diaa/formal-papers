module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.WalshPredictable

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Ordered Wiener Chaos for Periodic Space-Time White Noise

Constructs the ordered multiple Wiener–Itô integrals $I_n^{\mathrm{ord}} : L^2(\Delta_n) \to
L^2(\mu)$ on the time-ordered simplex $\Delta_n = \{t_1 < \dots < t_n\} \subset (\mathbb{R} \times
\mathbb{T}^1)^n$, establishes cross-degree orthogonality, the iterated Walsh integral identity on
$(0, T]^{n+1}$, and the Cameron–Martin Wick exponential expansion in $L^2(\mu)$.

## Main declarations

* `orderedSimplex`, `orderedSimplexMeasure`, `integral_orderedSimplex_prod_eq_div_factorial`,
  `integral_orderedSimplex_succ`.
* `OrderedRect`, `orderedRectFun`, `orderedRectOutFun`, `orderedWienerIntegral`.
* `orderedWienerIntegral_inner_eq_zero_of_ne`, `orderedWienerIntegral_zero_const`,
  `integral_orderedWienerIntegral_eq_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section OrderedSimplex

/-- The time-ordered $n$-simplex in $(\mathbb{R} \times \mathbb{T}^1)^n$. -/
def orderedSimplex (n : ℕ) : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
  {z | ∀ i j : Fin n, i < j → (z i).1 < (z j).1}

/-- The product Lebesgue–Haar measure restricted to the time-ordered $n$-simplex. -/
noncomputable def orderedSimplexMeasure (n : ℕ) :
    Measure (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
  (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1).restrict (orderedSimplex n)

lemma measurableSet_orderedSimplex (n : ℕ) : MeasurableSet (orderedSimplex n) := by
  have heq : orderedSimplex n =
      ⋂ i : Fin n, ⋂ j : Fin n, if i < j then {z | (z i).1 < (z j).1} else univ := by
    ext z; simp [orderedSimplex]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    exact measurableSet_lt (measurable_fst.comp (measurable_pi_apply i))
      (measurable_fst.comp (measurable_pi_apply j))
  · simp [h]

private lemma strictMono_perm_eq_one {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : StrictMono τ) :
    τ = 1 := by
  have hle : ∀ i : Fin n, i.1 ≤ (τ i).1 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_lt hk
      have h1 : m ≤ (τ ⟨m, hm⟩).1 := ih hm
      have hlt : (⟨m, hm⟩ : Fin n) < ⟨m + 1, hk⟩ := Nat.lt_succ_self m
      have h2 : (τ ⟨m, hm⟩).1 < (τ ⟨m + 1, hk⟩).1 := hτ hlt
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  have hsum : ∑ i : Fin n, (τ i).1 = ∑ i : Fin n, i.1 :=
    Fintype.sum_equiv τ (fun i ↦ (τ i).1) (fun i ↦ i.1) (fun _ ↦ rfl)
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), i.1 = (τ i).1 :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum.symm
  ext i
  exact (heq i (Finset.mem_univ i)).symm

private lemma measurePreserving_comp_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ z ∘ σ)
      (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1)
      (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n ↦ torusSpaceTimeMeasure 1) σ.symm
  have hfun : (MeasurableEquiv.piCongrLeft
      (fun _ : Fin n ↦ ℝ × UnitAddTorus (Fin 1)) σ.symm :
      (Fin n → ℝ × UnitAddTorus (Fin 1)) → (Fin n → ℝ × UnitAddTorus (Fin 1))) =
      fun z ↦ z ∘ σ := by
    funext z i
    simpa [MeasurableEquiv.coe_piCongrLeft] using Equiv.piCongrLeft_apply_apply
      (fun _ : Fin n ↦ ℝ × UnitAddTorus (Fin 1)) σ.symm z (σ i)
  rwa [hfun] at h

private lemma measure_timeDiag_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1) {z | (z i).1 = (z j).1} = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × UnitAddTorus (Fin 1)) i
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ torusSpaceTimeMeasure 1) i
    let S : Set ((ℝ × UnitAddTorus (Fin 1)) × (Fin m → ℝ × UnitAddTorus (Fin 1))) :=
      {p | p.1.1 = (p.2 j').1}
    have hS_meas : MeasurableSet S :=
      measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (measurable_fst.comp ((measurable_pi_apply j').comp measurable_snd))
    have hpre : e ⁻¹' S = {z | (z i).1 = (z (i.succAbove j')).1} := by
      ext z; simp [e, S, Fin.removeNth_apply]
    rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply_symm hS_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_meas)).mpr ?_
    refine .of_forall fun w ↦ ?_
    have hslice : (Prod.mk · w) ⁻¹' S =
        ({(w j').1} : Set ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1))) := by
      ext ⟨r, x⟩; simp [S]
    dsimp only
    rw [hslice]
    change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) _ = 0
    rw [Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma integrable_pi_prod {n : ℕ} {f : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hf : Integrable f (torusSpaceTimeMeasure 1)) :
    Integrable (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ ∏ k : Fin n, f (z k))
      (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hfin : IsFiniteMeasure (Measure.pi fun _ : Fin 0 ↦ torusSpaceTimeMeasure 1) := by
      refine ⟨?_⟩
      have hu : (univ : Set (Fin 0 → ℝ × UnitAddTorus (Fin 1))) = Set.univ.pi fun _ ↦ univ := by
        ext; simp
      rw [hu, Measure.pi_pi]; simp
    exact integrable_const 1
  | succ m ih =>
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ torusSpaceTimeMeasure 1) (0 : Fin (m + 1))
    let g : (ℝ × UnitAddTorus (Fin 1)) × (Fin m → ℝ × UnitAddTorus (Fin 1)) → ℝ :=
      fun p ↦ f p.1 * ∏ k : Fin m, f (p.2 k)
    have hg : Integrable g ((torusSpaceTimeMeasure 1).prod
        (Measure.pi fun _ : Fin m ↦ torusSpaceTimeMeasure 1)) := hf.mul_prod ih
    have hcomp : g ∘ (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ ℝ × UnitAddTorus (Fin 1)) 0) =
        fun z ↦ ∏ k : Fin (m + 1), f (z k) := by
      ext z
      simp only [Function.comp_apply, g, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      rfl
    rw [← hcomp]
    exact hmp.integrable_comp_of_integrable hg

/-- Permutation symmetry on the ordered simplex: integrating a product function over $\Delta_n$
yields $(\int f)^n / n!$. -/
theorem integral_orderedSimplex_prod_eq_div_factorial (n : ℕ)
    {f : ℝ × UnitAddTorus (Fin 1) → ℝ} (hf : Integrable f (torusSpaceTimeMeasure 1)) :
    ∫ z, (∏ k : Fin n, f (z k)) ∂orderedSimplexMeasure n =
      (∫ u, f u ∂torusSpaceTimeMeasure 1) ^ n / (Nat.factorial n : ℝ) := by
  let μ_pi : Measure (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
    Measure.pi fun _ ↦ torusSpaceTimeMeasure 1
  let F : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ := fun z ↦ ∏ k : Fin n, f (z k)
  let S : Equiv.Perm (Fin n) → Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
    fun σ ↦ (fun z ↦ z ∘ σ) ⁻¹' orderedSimplex n
  have hS_meas : ∀ σ, MeasurableSet (S σ) := fun σ ↦
    (measurePreserving_comp_perm n σ).measurable (measurableSet_orderedSimplex n)
  have hS_disj : Pairwise fun σ₁ σ₂ ↦ Disjoint (S σ₁) (S σ₂) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro z h1 h2
    apply hne
    have hst : StrictMono (σ₁⁻¹ * σ₂) := fun i j hij ↦ by
      by_contra hnot
      have hge : (σ₁⁻¹ * σ₂) j ≤ (σ₁⁻¹ * σ₂) i := not_lt.mp hnot
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact hij.ne ((σ₁⁻¹ * σ₂).injective heq).symm
      · have ha : (z (σ₂ i)).1 < (z (σ₂ j)).1 := h2 i j hij
        have hb : (z (σ₁ ((σ₁⁻¹ * σ₂) j))).1 < (z (σ₁ ((σ₁⁻¹ * σ₂) i))).1 := h1 _ _ hlt
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def,
          Equiv.apply_symm_apply] at hb
        linarith
    exact inv_mul_eq_one.mp (strictMono_perm_eq_one hst)
  have hcompl_zero : μ_pi (⋃ σ : Equiv.Perm (Fin n), S σ)ᶜ = 0 := by
    have hsub : (⋃ σ : Equiv.Perm (Fin n), S σ)ᶜ ⊆
        ⋃ i : Fin n, ⋃ j : Fin n, if i ≠ j then {z | (z i).1 = (z j).1} else ∅ := by
      intro z hz
      by_contra hnot
      simp only [mem_iUnion, not_exists] at hnot
      have hne_time : ∀ i j : Fin n, i ≠ j → (z i).1 ≠ (z j).1 := fun i j hij heq ↦
        (hnot i j) (by split_ifs; exact heq)
      let σ := Tuple.sort (fun i : Fin n ↦ (z i).1)
      have hmono := Tuple.monotone_sort (fun i : Fin n ↦ (z i).1)
      have hmem : z ∈ S σ := fun i j hij ↦
        lt_of_le_of_ne (hmono hij.le) (hne_time _ _ (fun h ↦ hij.ne (σ.injective h)))
      exact hz (mem_iUnion.mpr ⟨σ, hmem⟩)
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_
    split_ifs with hij
    · exact measure_timeDiag_eq_zero hij
    · exact measure_empty
  have hF_int : Integrable F μ_pi := integrable_pi_prod hf
  have hperm_int : ∀ σ : Equiv.Perm (Fin n),
      ∫ z in S σ, F z ∂μ_pi = ∫ z in orderedSimplex n, F z ∂μ_pi := fun σ ↦ by
    have hF_inv : ∀ z, F (z ∘ σ) = F z := fun z ↦
      Fintype.prod_equiv σ (fun k ↦ f (z (σ k))) (fun k ↦ f (z k)) (fun _ ↦ rfl)
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ × UnitAddTorus (Fin 1)) σ.symm
    have hfun : (e : (Fin n → ℝ × UnitAddTorus (Fin 1)) →
        (Fin n → ℝ × UnitAddTorus (Fin 1))) = fun z ↦ z ∘ σ := by
      funext z i
      simpa [e, MeasurableEquiv.coe_piCongrLeft] using Equiv.piCongrLeft_apply_apply
        (fun _ : Fin n ↦ ℝ × UnitAddTorus (Fin 1)) σ.symm z (σ i)
    have hcomp := (measurePreserving_piCongrLeft (fun _ : Fin n ↦ torusSpaceTimeMeasure 1)
      σ.symm).setIntegral_preimage_emb e.measurableEmbedding F (orderedSimplex n)
    rw [hfun] at hcomp
    calc ∫ z in S σ, F z ∂μ_pi
        = ∫ z in S σ, F (z ∘ σ) ∂μ_pi := by simp_rw [hF_inv]
      _ = ∫ z in orderedSimplex n, F z ∂μ_pi := hcomp
  have hunion : ∫ z, F z ∂μ_pi = ∑ σ : Equiv.Perm (Fin n), ∫ z in S σ, F z ∂μ_pi := by
    have hae : (⋃ σ : Equiv.Perm (Fin n), S σ : Set _) =ᵐ[μ_pi] univ := by
      rw [ae_eq_univ]; exact hcompl_zero
    have hbi : (⋃ σ : Equiv.Perm (Fin n), S σ) =
        ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), S σ := by simp
    rw [← setIntegral_univ, ← setIntegral_congr_set hae, hbi,
      integral_biUnion_finset Finset.univ (fun σ _ ↦ hS_meas σ)
        (fun σ₁ _ σ₂ _ h ↦ hS_disj h) (fun σ _ ↦ hF_int.integrableOn)]
  have hfull : ∫ z, F z ∂μ_pi = (∫ u, f u ∂torusSpaceTimeMeasure 1) ^ n := by
    simpa [F, μ_pi, Fintype.card_fin] using
      integral_fintype_prod_eq_pow (ι := Fin n) (μ := torusSpaceTimeMeasure 1) f
  have hsum : (Nat.factorial n : ℝ) * ∫ z in orderedSimplex n, F z ∂μ_pi =
      (∫ u, f u ∂torusSpaceTimeMeasure 1) ^ n := by
    rw [← hfull, hunion]
    simp_rw [hperm_int]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [eq_div_iff hfact_pos.ne', mul_comm]
  exact hsum

lemma memLp_two_orderedSimplex_prod (n : ℕ) {f : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hf : MemLp f 2 (torusSpaceTimeMeasure 1)) :
    MemLp (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ ∏ k : Fin n, f (z k)) 2
      (orderedSimplexMeasure n) := by
  have hasm : AEStronglyMeasurable (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
      ∏ k : Fin n, f (z k)) (orderedSimplexMeasure n) := by
    refine Finset.aestronglyMeasurable_fun_prod _ fun k _ ↦ ?_
    have hqmp : QuasiMeasurePreserving (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ z k)
        (orderedSimplexMeasure n) (torusSpaceTimeMeasure 1) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ torusSpaceTimeMeasure 1) k).mono_left
        Measure.restrict_le_self.absolutelyContinuous
    exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  refine (memLp_two_iff_integrable_sq hasm).mpr ?_
  have hint : Integrable (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ ∏ k : Fin n, (f (z k)) ^ 2)
      (orderedSimplexMeasure n) := (integrable_pi_prod hf.integrable_sq).integrableOn
  exact hint.congr (.of_forall fun z ↦ Finset.prod_pow Finset.univ 2 (fun k ↦ f (z k)))

theorem integral_orderedSimplex_prod_sq (n : ℕ) {f : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hf : MemLp f 2 (torusSpaceTimeMeasure 1)) :
    ∫ z, (∏ k : Fin n, f (z k)) ^ 2 ∂orderedSimplexMeasure n =
      (∫ u, (f u) ^ 2 ∂torusSpaceTimeMeasure 1) ^ n / (Nat.factorial n : ℝ) := by
  have heq : (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ (∏ k : Fin n, f (z k)) ^ 2) =
      fun z ↦ ∏ k : Fin n, (f (z k)) ^ 2 := by
    ext z; exact (Finset.prod_pow Finset.univ 2 (fun k ↦ f (z k))).symm
  rw [heq]
  exact integral_orderedSimplex_prod_eq_div_factorial n hf.integrable_sq

/-- Fubini peeling of the largest time coordinate on the ordered $(n + 1)$-simplex. -/
theorem integral_orderedSimplex_succ (n : ℕ)
    {F : (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) → ℝ}
    (hF : Integrable F (orderedSimplexMeasure (n + 1))) :
    ∫ z, F z ∂orderedSimplexMeasure (n + 1) =
      ∫ u, (∫ w, (if ∀ k : Fin n, (w k).1 < u.1 then F (Fin.snoc w u) else 0)
        ∂orderedSimplexMeasure n) ∂torusSpaceTimeMeasure 1 := by
  let μ_pi : Measure (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) :=
    Measure.pi fun _ ↦ torusSpaceTimeMeasure 1
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ ℝ × UnitAddTorus (Fin 1)) (Fin.last n)
  have hmp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ torusSpaceTimeMeasure 1) (Fin.last n)
  have hsymm : ∀ p : (ℝ × UnitAddTorus (Fin 1)) × (Fin n → ℝ × UnitAddTorus (Fin 1)),
      e.symm p = Fin.snoc p.2 p.1 := fun ⟨u, w⟩ ↦ by
    funext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [e]
    · simp [e]
  have hmem_iff : ∀ u w, Fin.snoc w u ∈ orderedSimplex (n + 1) ↔
      w ∈ orderedSimplex n ∧ ∀ k : Fin n, (w k).1 < u.1 := fun u w ↦ by
    constructor
    · intro h
      refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
      · have h1 := h i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
        simpa using h1
      · have h1 := h k.castSucc (Fin.last n) k.castSucc_lt_last
        simpa using h1
    · rintro ⟨hw, hlt⟩ i j hij
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij
      · intro hi
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
        simpa using hlt i'
      · intro hi
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (hi.trans j'.castSucc_lt_last).ne
        simpa using hw i' j' (Fin.castSucc_lt_castSucc_iff.mp hi)
  have hind_int : Integrable ((orderedSimplex (n + 1)).indicator F) μ_pi :=
    (integrable_indicator_iff (measurableSet_orderedSimplex (n + 1))).mpr hF
  have hprod_int : Integrable (fun p : (ℝ × UnitAddTorus (Fin 1)) ×
      (Fin n → ℝ × UnitAddTorus (Fin 1)) ↦ (orderedSimplex (n + 1)).indicator F (e.symm p))
      ((torusSpaceTimeMeasure 1).prod (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1)) :=
    hmp.symm.integrable_comp_of_integrable hind_int
  rw [orderedSimplexMeasure, ← integral_indicator (measurableSet_orderedSimplex (n + 1)),
    ← hmp.symm.integral_comp' (g := (orderedSimplex (n + 1)).indicator F),
    integral_prod _ hprod_int]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [orderedSimplexMeasure, ← integral_indicator (measurableSet_orderedSimplex n)]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [hsymm (u, w)]
  by_cases hw : w ∈ orderedSimplex n
  · by_cases hu : ∀ k : Fin n, (w k).1 < u.1
    · have hsnoc : Fin.snoc w u ∈ orderedSimplex (n + 1) := (hmem_iff u w).mpr ⟨hw, hu⟩
      simp [Set.indicator_of_mem hsnoc, Set.indicator_of_mem hw, hu]
    · have hsnoc : Fin.snoc w u ∉ orderedSimplex (n + 1) := fun h ↦ hu ((hmem_iff u w).mp h).2
      simp [Set.indicator_of_notMem hsnoc, Set.indicator_of_mem hw, hu]
  · have hsnoc : Fin.snoc w u ∉ orderedSimplex (n + 1) := fun h ↦ hw ((hmem_iff u w).mp h).1
    simp [Set.indicator_of_notMem hsnoc, Set.indicator_of_notMem hw]

lemma integral_orderedSimplexMeasure_eq_pi {n : ℕ}
    {F : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ}
    (hF : ∀ z, z ∉ orderedSimplex n → F z = 0) :
    ∫ z, F z ∂orderedSimplexMeasure n =
      ∫ z, F z ∂(Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1) := by
  rw [orderedSimplexMeasure, ← integral_indicator (measurableSet_orderedSimplex n)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ orderedSimplex n
  · simp [Set.indicator_of_mem hz]
  · simp [Set.indicator_of_notMem hz, hF z hz]

end OrderedSimplex

section OrderedRectangles

/-- Elementary time-ordered rectangle of degree $n$: disjoint ordered half-open time intervals
$(a_0, b_0], \dots, (a_{n-1}, b_{n-1}]$ with $b_i \le a_j$ for $i < j$ and spatial profiles
$\varphi_k \in L^2(\mathbb{T}^1)$. -/
structure OrderedRect (n : ℕ) where
  /-- Left endpoints of the ordered time intervals. -/
  a : Fin n → ℝ
  /-- Right endpoints of the ordered time intervals. -/
  b : Fin n → ℝ
  /-- Spatial $L^2(\mathbb{T}^1)$ profiles on each time interval. -/
  φ : Fin n → UnitAddTorus (Fin 1) → ℝ
  hab : ∀ k, a k ≤ b k
  hord : ∀ i j : Fin n, i < j → b i ≤ a j
  hφ : ∀ k, MemLp (φ k) 2 (volume : Measure (UnitAddTorus (Fin 1)))

/-- Kernel on $(\mathbb{R} \times \mathbb{T}^1)^n$ associated to an ordered rectangle. -/
noncomputable def orderedRectFun {n : ℕ} (r : OrderedRect n)
    (z : Fin n → ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  ∏ k : Fin n, rectKernel (r.a k) (r.b k) (r.φ k) (z k)

/-- Random product of independent white-noise evaluations associated to an ordered rectangle. -/
noncomputable def orderedRectOutFun {Ω : Type*} (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) {n : ℕ}
    (r : OrderedRect n) (om : Ω) : ℝ :=
  ∏ k : Fin n, W (rectKernel (r.a k) (r.b k) (r.φ k)) om

@[simp] lemma orderedRectFun_apply {n : ℕ} (r : OrderedRect n)
    (z : Fin n → ℝ × UnitAddTorus (Fin 1)) :
    orderedRectFun r z = ∏ k : Fin n, rectKernel (r.a k) (r.b k) (r.φ k) (z k) := rfl

@[simp] lemma orderedRectOutFun_apply {Ω : Type*} (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ)
    {n : ℕ} (r : OrderedRect n) (om : Ω) :
    orderedRectOutFun W r om = ∏ k : Fin n, W (rectKernel (r.a k) (r.b k) (r.φ k)) om := rfl

lemma orderedRectFun_eq_zero_of_notMem {n : ℕ} (r : OrderedRect n)
    {z : Fin n → ℝ × UnitAddTorus (Fin 1)} (hz : z ∉ orderedSimplex n) :
    orderedRectFun r z = 0 := by
  by_contra hne
  apply hz
  intro i j hij
  have hi : rectKernel (r.a i) (r.b i) (r.φ i) (z i) ≠ 0 :=
    fun h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hj : rectKernel (r.a j) (r.b j) (r.φ j) (z j) ≠ 0 :=
    fun h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  have hbi : (z i).1 ≤ r.b i := by
    by_contra h; exact hi (by simp [rectKernel_apply, h])
  have haj : r.a j < (z j).1 := by
    by_contra h; exact hj (by simp [rectKernel_apply, h])
  exact lt_of_le_of_lt (hbi.trans (r.hord i j hij)) haj

lemma memLp_orderedRectFun {n : ℕ} (r : OrderedRect n) :
    MemLp (orderedRectFun r) 2 (orderedSimplexMeasure n) := by
  have hprod : ∀ {m : ℕ} (q : OrderedRect m),
      Integrable (fun z : Fin m → ℝ × UnitAddTorus (Fin 1) ↦
        ∏ k : Fin m, (rectKernel (q.a k) (q.b k) (q.φ k) (z k)) ^ 2)
        (Measure.pi fun _ : Fin m ↦ torusSpaceTimeMeasure 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have hfin : IsFiniteMeasure (Measure.pi fun _ : Fin 0 ↦ torusSpaceTimeMeasure 1) := by
        refine ⟨?_⟩
        have hu : (univ : Set (Fin 0 → ℝ × UnitAddTorus (Fin 1))) = Set.univ.pi fun _ ↦ univ := by
          ext; simp
        rw [hu, Measure.pi_pi]; simp
      exact integrable_const 1
    | succ m ih =>
      intro q
      let q' : OrderedRect m :=
        ⟨fun k ↦ q.a k.succ, fun k ↦ q.b k.succ, fun k ↦ q.φ k.succ,
          fun k ↦ q.hab k.succ, fun _ _ hij ↦ q.hord _ _ (Fin.succ_lt_succ_iff.mpr hij),
          fun k ↦ q.hφ k.succ⟩
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ torusSpaceTimeMeasure 1) (0 : Fin (m + 1))
      have hg : Integrable (fun p : (ℝ × UnitAddTorus (Fin 1)) ×
          (Fin m → ℝ × UnitAddTorus (Fin 1)) ↦
          (rectKernel (q.a 0) (q.b 0) (q.φ 0) p.1) ^ 2 *
            ∏ k : Fin m, (rectKernel (q'.a k) (q'.b k) (q'.φ k) (p.2 k)) ^ 2)
          ((torusSpaceTimeMeasure 1).prod (Measure.pi fun _ : Fin m ↦ torusSpaceTimeMeasure 1)) :=
        (memLp_rectKernel (q.a 0) (q.b 0) (q.hφ 0)).integrable_sq.mul_prod (ih q')
      have hcomp : (fun p : (ℝ × UnitAddTorus (Fin 1)) × (Fin m → ℝ × UnitAddTorus (Fin 1)) ↦
          (rectKernel (q.a 0) (q.b 0) (q.φ 0) p.1) ^ 2 *
            ∏ k : Fin m, (rectKernel (q'.a k) (q'.b k) (q'.φ k) (p.2 k)) ^ 2) ∘
          (MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (m + 1) ↦ ℝ × UnitAddTorus (Fin 1)) 0) =
          fun z ↦ ∏ k : Fin (m + 1), (rectKernel (q.a k) (q.b k) (q.φ k) (z k)) ^ 2 := by
        ext z
        simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ,
          q']
        rfl
      rw [← hcomp]
      exact hmp.integrable_comp_of_integrable hg
  have hasm : AEStronglyMeasurable (orderedRectFun r) (orderedSimplexMeasure n) := by
    refine Finset.aestronglyMeasurable_fun_prod _ fun k _ ↦ ?_
    have hqmp : QuasiMeasurePreserving (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ z k)
        (orderedSimplexMeasure n) (torusSpaceTimeMeasure 1) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ torusSpaceTimeMeasure 1) k).mono_left
        Measure.restrict_le_self.absolutelyContinuous
    exact (memLp_rectKernel (r.a k) (r.b k)
      (r.hφ k)).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  refine (memLp_two_iff_integrable_sq hasm).mpr ?_
  exact (hprod r).integrableOn.congr (.of_forall fun z ↦ by
    simp only [orderedRectFun_apply, Finset.prod_pow])

/-- The $L^2(\Delta_n)$ class of an ordered rectangle kernel. -/
noncomputable def orderedRectLp (n : ℕ) (r : OrderedRect n) :
    Lp ℝ 2 (orderedSimplexMeasure n) :=
  (memLp_orderedRectFun r).toLp (orderedRectFun r)

lemma orderedRectLp_coeFn (n : ℕ) (r : OrderedRect n) :
    (orderedRectLp n r : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ) =ᵐ[orderedSimplexMeasure n]
      orderedRectFun r :=
  (memLp_orderedRectFun r).coeFn_toLp

lemma integral_orderedRectFun_mul {n : ℕ} (r₁ r₂ : OrderedRect n) :
    ∫ z, orderedRectFun r₁ z * orderedRectFun r₂ z ∂orderedSimplexMeasure n =
      ∏ k : Fin n, ∫ u, rectKernel (r₁.a k) (r₁.b k) (r₁.φ k) u *
        rectKernel (r₂.a k) (r₂.b k) (r₂.φ k) u ∂torusSpaceTimeMeasure 1 := by
  have hind : (orderedSimplex n).indicator (fun z ↦ orderedRectFun r₁ z * orderedRectFun r₂ z) =
      fun z ↦ orderedRectFun r₁ z * orderedRectFun r₂ z := by
    ext z
    by_cases hz : z ∈ orderedSimplex n
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, orderedRectFun_eq_zero_of_notMem r₁ hz, zero_mul]
  rw [orderedSimplexMeasure, ← integral_indicator (measurableSet_orderedSimplex n), hind]
  have hprod : (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
      orderedRectFun r₁ z * orderedRectFun r₂ z) =
      fun z ↦ ∏ k : Fin n, rectKernel (r₁.a k) (r₁.b k) (r₁.φ k) (z k) *
        rectKernel (r₂.a k) (r₂.b k) (r₂.φ k) (z k) := by
    ext z; simp only [orderedRectFun_apply, Finset.prod_mul_distrib]
  rw [hprod]
  exact integral_fin_nat_prod_eq_prod (f := fun k u ↦
    rectKernel (r₁.a k) (r₁.b k) (r₁.φ k) u * rectKernel (r₂.a k) (r₂.b k) (r₂.φ k) u)

private lemma indepFun_whiteNoise_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {S T : Type*} (ψ : S → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (η : T → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (hψ : ∀ s, MemLp (ψ s) 2 (torusSpaceTimeMeasure 1))
    (hη : ∀ t, MemLp (η t) 2 (torusSpaceTimeMeasure 1))
    (horth : ∀ s t, ∫ z, ψ s z * η t z ∂torusSpaceTimeMeasure 1 = 0) :
    IndepFun (fun om s ↦ W (ψ s) om) (fun om t ↦ W (η t) om) μ := by
  have hgp : IsGaussianProcess (Sum.elim (fun s ↦ W (ψ s)) (fun t ↦ W (η t))) μ := by
    have heq : Sum.elim (fun s ↦ W (ψ s)) (fun t ↦ W (η t)) = W ∘ Sum.elim ψ η := by
      ext s om; cases s <;> rfl
    rw [heq]
    exact hW.isGaussianProcess.comp_right (Sum.elim ψ η)
  exact hgp.indepFun_of_covariance_eq_zero
    (fun s ↦ hW.isGaussianProcess.aemeasurable (ψ s))
    (fun t ↦ hW.isGaussianProcess.aemeasurable (η t))
    (fun s t ↦ by rw [hW.covariance_eq (hψ s) (hη t), horth s t])

lemma iIndepFun_whiteNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {ι : Type*} (ψ : ι → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (hψ : ∀ i, MemLp (ψ i) 2 (torusSpaceTimeMeasure 1))
    (horth : ∀ i j, i ≠ j → ∫ z, ψ i z * ψ j z ∂torusSpaceTimeMeasure 1 = 0) :
    iIndepFun (fun i om ↦ W (ψ i) om) μ := by
  have hgp : IsGaussianProcess (fun (p : (i : ι) × Unit) om ↦ W (ψ p.1) om) μ :=
    hW.isGaussianProcess.comp_right (fun p : (i : ι) × Unit ↦ ψ p.1)
  have hind := hgp.iIndepFun_of_covariance_eq_zero (S := fun _ ↦ Unit)
    (fun i _ ↦ hW.isGaussianProcess.aemeasurable (ψ i))
    (fun i j hij _ _ ↦ by rw [hW.covariance_eq (hψ i) (hψ j), horth i j hij])
  exact hind.comp (fun _ f ↦ f ()) (fun _ ↦ measurable_pi_apply ())

lemma rectKernel_disjoint_integral {a₁ b₁ a₂ b₂ : ℝ} (hord : b₁ ≤ a₂)
    (φ₁ φ₂ : UnitAddTorus (Fin 1) → ℝ) :
    ∫ z, rectKernel a₁ b₁ φ₁ z * rectKernel a₂ b₂ φ₂ z ∂torusSpaceTimeMeasure 1 = 0 := by
  have h0 : ∀ z, rectKernel a₁ b₁ φ₁ z * rectKernel a₂ b₂ φ₂ z = 0 := fun z ↦ by
    simp only [rectKernel_apply]
    split_ifs with h1 h2
    · linarith [h1.2, h2.1]
    · simp
    · simp
    · simp
  simp_rw [h0]
  exact integral_zero _ _

lemma iIndepFun_orderedRect {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {n : ℕ} (r : OrderedRect n) :
    iIndepFun (fun k : Fin n ↦ W (rectKernel (r.a k) (r.b k) (r.φ k))) μ := by
  refine iIndepFun_whiteNoise hW (fun k ↦ rectKernel (r.a k) (r.b k) (r.φ k))
    (fun k ↦ memLp_rectKernel (r.a k) (r.b k) (r.hφ k)) fun i j hij ↦ ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact rectKernel_disjoint_integral (r.hord i j hlt) (r.φ i) (r.φ j)
  · simp_rw [mul_comm (rectKernel (r.a i) (r.b i) (r.φ i) _)]
    exact rectKernel_disjoint_integral (r.hord j i hgt) (r.φ j) (r.φ i)

lemma memLp_orderedRectOutFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {n : ℕ} (r : OrderedRect n) : MemLp (orderedRectOutFun W r) 2 μ := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hasm : AEStronglyMeasurable (orderedRectOutFun W r) μ :=
    Finset.aestronglyMeasurable_fun_prod _ fun k _ ↦ (hW.memLp_two _).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hasm).mpr ⟨hasm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  have hX_ind := iIndepFun_orderedRect hW r
  let Z : Fin n → Ω → ℝ := fun k ↦
    (hW.memLp_two (rectKernel (r.a k) (r.b k) (r.φ k))).aestronglyMeasurable.mk _
  have hZ_ae : ∀ k, W (rectKernel (r.a k) (r.b k) (r.φ k)) =ᵐ[μ] Z k := fun k ↦
    (hW.memLp_two _).aestronglyMeasurable.ae_eq_mk
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    (hW.memLp_two _).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hsq_ind : iIndepFun (fun k om ↦ ‖(Z k om) ^ 2‖ₑ) μ :=
    (hX_ind.congr hZ_ae).comp (fun _ x ↦ ‖x ^ 2‖ₑ) (fun _ ↦ (measurable_id.pow_const 2).eNorm)
  have hae_norm : (fun om ↦ ‖(orderedRectOutFun W r om) ^ 2‖ₑ) =ᵐ[μ]
      fun om ↦ ∏ k : Fin n, ‖(Z k om) ^ 2‖ₑ := by
    filter_upwards [ae_all_iff.mpr hZ_ae] with om hom
    rw [orderedRectOutFun_apply, Real.eNorm_eq_ofReal (sq_nonneg _), ← Finset.prod_pow,
      ENNReal.ofReal_prod_of_nonneg fun k _ ↦ sq_nonneg _]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [hom k, Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [lintegral_congr_ae hae_norm,
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hsq_ind
      (fun k ↦ ((hZ_meas k).pow_const 2).eNorm)]
  refine ENNReal.prod_lt_top fun k _ ↦ ?_
  have hZ_lp : MemLp (Z k) 2 μ := (hW.memLp_two _).ae_eq (hZ_ae k)
  exact hZ_lp.integrable_sq.2

/-- The $L^2(\mu)$ class of an ordered rectangle white-noise product. -/
noncomputable def orderedRectOutLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (n : ℕ) (r : OrderedRect n) : Lp ℝ 2 μ :=
  (memLp_orderedRectOutFun hW r).toLp (orderedRectOutFun W r)

lemma orderedRectOutLp_coeFn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (n : ℕ) (r : OrderedRect n) :
    (orderedRectOutLp hW n r : Ω → ℝ) =ᵐ[μ] orderedRectOutFun W r :=
  (memLp_orderedRectOutFun hW r).coeFn_toLp

private lemma integral_orderedRectOutFun_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {n : ℕ} (hn : 0 < n) (r : OrderedRect n) :
    ∫ om, orderedRectOutFun W r om ∂μ = 0 := by
  have hind := iIndepFun_orderedRect hW r
  simp_rw [orderedRectOutFun_apply]
  rw [hind.integral_fun_prod_eq_prod_integral
    (fun k ↦ (hW.memLp_two _).aestronglyMeasurable)]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    (hW.integral_eq_zero _ (memLp_rectKernel _ _ (r.hφ ⟨0, hn⟩)))

/-- Prefix of length $n$ obtained by dropping the last coordinate of an ordered rectangle of
degree $n + 1$. -/
def orderedRectInit {n : ℕ} (r : OrderedRect (n + 1)) : OrderedRect n where
  a k := r.a k.castSucc
  b k := r.b k.castSucc
  φ k := r.φ k.castSucc
  hab k := r.hab k.castSucc
  hord _ _ hij := r.hord _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)
  hφ k := r.hφ k.castSucc

@[simp] lemma orderedRectInit_a {n : ℕ} (r : OrderedRect (n + 1)) (k : Fin n) :
    (orderedRectInit r).a k = r.a k.castSucc := rfl

@[simp] lemma orderedRectInit_b {n : ℕ} (r : OrderedRect (n + 1)) (k : Fin n) :
    (orderedRectInit r).b k = r.b k.castSucc := rfl

@[simp] lemma orderedRectInit_φ {n : ℕ} (r : OrderedRect (n + 1)) (k : Fin n) :
    (orderedRectInit r).φ k = r.φ k.castSucc := rfl

private lemma rectKernel_split_at (a b c : ℝ) (hac : a ≤ c) (φ : UnitAddTorus (Fin 1) → ℝ) :
    ∀ z, rectKernel a b φ z =
      rectKernel a (min b c) φ z + rectKernel (min b c) b φ z := fun z ↦ by
  simp only [rectKernel_apply]
  by_cases h1 : a < z.1 ∧ z.1 ≤ b
  · by_cases h2 : z.1 ≤ min b c
    · have hnot : ¬ (min b c < z.1) := not_lt.mpr h2
      simp only [h1, h2, hnot, and_true, ↓reduceIte, add_zero]
    · have hgt : min b c < z.1 := not_le.mp h2
      simp only [h1, h2, hgt, and_true, and_false, ↓reduceIte, zero_add]
  · have hnot1 : ¬ (a < z.1 ∧ z.1 ≤ min b c) := fun h ↦ h1 ⟨h.1, h.2.trans (min_le_left b c)⟩
    have hnot2 : ¬ (min b c < z.1 ∧ z.1 ≤ b) := fun h ↦ by
      by_cases hbc : b ≤ c
      · rw [min_eq_left hbc] at h; linarith [h.1, h.2]
      · rw [min_eq_right (le_of_not_ge hbc)] at h
        exact h1 ⟨lt_of_le_of_lt hac h.1, h.2⟩
    simp only [h1, hnot1, hnot2, ↓reduceIte, add_zero]

private lemma integral_orderedRectOutFun_mul_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {m' n' : ℕ} (r₁ : OrderedRect (m' + 1)) (r₂ : OrderedRect (n' + 1))
    (hle : r₁.a (Fin.last m') ≤ r₂.a (Fin.last n')) :
    ∫ om, orderedRectOutFun W r₁ om * orderedRectOutFun W r₂ om ∂μ =
      (∫ om, orderedRectOutFun W (orderedRectInit r₁) om *
        orderedRectOutFun W (orderedRectInit r₂) om ∂μ) *
      (∫ u, rectKernel (r₁.a (Fin.last m')) (r₁.b (Fin.last m')) (r₁.φ (Fin.last m')) u *
        rectKernel (r₂.a (Fin.last n')) (r₂.b (Fin.last n')) (r₂.φ (Fin.last n')) u
        ∂torusSpaceTimeMeasure 1) := by
  let c := r₂.a (Fin.last n')
  let a₁ := r₁.a (Fin.last m')
  let b₁ := r₁.b (Fin.last m')
  let φ₁ := r₁.φ (Fin.last m')
  let R_lo := rectKernel a₁ (min b₁ c) φ₁
  let R_hi := rectKernel (min b₁ c) b₁ φ₁
  let S_last := rectKernel c (r₂.b (Fin.last n')) (r₂.φ (Fin.last n'))
  have hR_lo_lp : MemLp R_lo 2 (torusSpaceTimeMeasure 1) :=
    memLp_rectKernel a₁ (min b₁ c) (r₁.hφ (Fin.last m'))
  have hR_hi_lp : MemLp R_hi 2 (torusSpaceTimeMeasure 1) :=
    memLp_rectKernel (min b₁ c) b₁ (r₁.hφ (Fin.last m'))
  have hS_last_lp : MemLp S_last 2 (torusSpaceTimeMeasure 1) :=
    memLp_rectKernel c (r₂.b (Fin.last n')) (r₂.hφ (Fin.last n'))
  have hR_eq : rectKernel a₁ b₁ φ₁ = R_lo + R_hi := by
    ext z; exact rectKernel_split_at a₁ b₁ c hle φ₁ z
  let r₁_lo : OrderedRect (m' + 1) :=
    { a := r₁.a
      b := fun k ↦ if k = Fin.last m' then min b₁ c else r₁.b k
      φ := r₁.φ
      hab := fun k ↦ by
        by_cases hk : k = Fin.last m'
        · subst hk; simpa [a₁, b₁] using le_min (r₁.hab _) hle
        · simp [hk, r₁.hab k]
      hord := fun i j hij ↦ by
        have hi : i ≠ Fin.last m' := ne_of_lt (lt_of_lt_of_le hij (Fin.le_last j))
        simp [hi, r₁.hord i j hij]
      hφ := r₁.hφ }
  let r₁_hi : OrderedRect (m' + 1) :=
    { a := fun k ↦ if k = Fin.last m' then min b₁ c else r₁.a k
      b := r₁.b
      φ := r₁.φ
      hab := fun k ↦ by
        by_cases hk : k = Fin.last m'
        · subst hk; simp [b₁]
        · simp [hk, r₁.hab k]
      hord := fun i j hij ↦ by
        by_cases hj : j = Fin.last m'
        · subst hj
          simp only [↓reduceIte]
          exact (r₁.hord i (Fin.last m') hij).trans (le_min (r₁.hab _) hle)
        · simp [hj, r₁.hord i j hij]
      hφ := r₁.hφ }
  have hlo_eq : ∀ om, orderedRectOutFun W r₁_lo om =
      orderedRectOutFun W (orderedRectInit r₁) om * W R_lo om := fun om ↦ by
    simp only [orderedRectOutFun_apply, Fin.prod_univ_castSucc, r₁_lo, orderedRectInit,
      Fin.castSucc_ne_last, ↓reduceIte, R_lo, a₁, b₁, φ₁]
  have hhi_eq : ∀ om, orderedRectOutFun W r₁_hi om =
      orderedRectOutFun W (orderedRectInit r₁) om * W R_hi om := fun om ↦ by
    simp only [orderedRectOutFun_apply, Fin.prod_univ_castSucc, r₁_hi, orderedRectInit,
      Fin.castSucc_ne_last, ↓reduceIte, R_hi, b₁, φ₁]
  have hr₁_eq : ∀ om, orderedRectOutFun W r₁ om =
      orderedRectOutFun W (orderedRectInit r₁) om * W (rectKernel a₁ b₁ φ₁) om := fun om ↦ by
    simp only [orderedRectOutFun_apply, Fin.prod_univ_castSucc, orderedRectInit, a₁, b₁, φ₁]
  have hr₂_eq : ∀ om, orderedRectOutFun W r₂ om =
      orderedRectOutFun W (orderedRectInit r₂) om * W S_last om := fun om ↦ by
    simp only [orderedRectOutFun_apply, Fin.prod_univ_castSucc, orderedRectInit, S_last, c]
  have hae_split : (fun om ↦ orderedRectOutFun W r₁ om * orderedRectOutFun W r₂ om) =ᵐ[μ]
      fun om ↦ orderedRectOutFun W r₁_lo om * orderedRectOutFun W r₂ om +
        orderedRectOutFun W r₁_hi om * orderedRectOutFun W r₂ om := by
    have hadd := hW.map_add R_lo R_hi hR_lo_lp hR_hi_lp
    rw [← hR_eq] at hadd
    filter_upwards [hadd] with om hom
    rw [hr₁_eq, hlo_eq, hhi_eq, hom, Pi.add_apply]
    ring
  have hint_lo : Integrable (fun om ↦ orderedRectOutFun W r₁_lo om * orderedRectOutFun W r₂ om) μ :=
    (memLp_orderedRectOutFun hW r₁_lo).integrable_mul (memLp_orderedRectOutFun hW r₂)
  have hint_hi : Integrable (fun om ↦ orderedRectOutFun W r₁_hi om * orderedRectOutFun W r₂ om) μ :=
    (memLp_orderedRectOutFun hW r₁_hi).integrable_mul (memLp_orderedRectOutFun hW r₂)
  rw [integral_congr_ae hae_split, integral_add hint_lo hint_hi]
  have hterm1 : ∫ om, orderedRectOutFun W r₁_lo om * orderedRectOutFun W r₂ om ∂μ = 0 := by
    let ψ : Fin (m' + 1) ⊕ Fin n' → ℝ × UnitAddTorus (Fin 1) → ℝ :=
      Sum.elim (fun k ↦ rectKernel (r₁_lo.a k) (r₁_lo.b k) (r₁_lo.φ k))
        (fun j ↦ rectKernel (r₂.a j.castSucc) (r₂.b j.castSucc) (r₂.φ j.castSucc))
    have hψ_lp : ∀ s, MemLp (ψ s) 2 (torusSpaceTimeMeasure 1) := fun s ↦ by
      cases s with
      | inl k => exact memLp_rectKernel _ _ (r₁_lo.hφ k)
      | inr j => exact memLp_rectKernel _ _ (r₂.hφ j.castSucc)
    have hψ_orth : ∀ s (_ : Unit), ∫ z, ψ s z * S_last z ∂torusSpaceTimeMeasure 1 = 0 := by
      intro s _
      cases s with
      | inl k =>
        have hbk : r₁_lo.b k ≤ c := by
          dsimp only [r₁_lo]
          by_cases hk : k = Fin.last m'
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            exact (r₁.hord k (Fin.last m') (lt_of_le_of_ne (Fin.le_last k) hk)).trans hle
        exact rectKernel_disjoint_integral hbk _ _
      | inr j =>
        exact rectKernel_disjoint_integral (r₂.hord j.castSucc (Fin.last n') j.castSucc_lt_last) _ _
    have hind := indepFun_whiteNoise_split hW ψ (fun _ : Unit ↦ S_last) hψ_lp
      (fun _ ↦ hS_last_lp) hψ_orth
    let Fpast : (Fin (m' + 1) ⊕ Fin n' → ℝ) → ℝ :=
      fun u ↦ (∏ k : Fin (m' + 1), u (Sum.inl k)) * (∏ j : Fin n', u (Sum.inr j))
    have hFpast_m : Measurable Fpast :=
      (Finset.measurable_prod _ fun k _ ↦ measurable_pi_apply (Sum.inl k)).mul
        (Finset.measurable_prod _ fun j _ ↦ measurable_pi_apply (Sum.inr j))
    have hind' : IndepFun (fun om ↦ orderedRectOutFun W r₁_lo om *
        orderedRectOutFun W (orderedRectInit r₂) om) (W S_last) μ :=
      hind.comp hFpast_m (measurable_pi_apply ())
    have hrew : (fun om ↦ orderedRectOutFun W r₁_lo om * orderedRectOutFun W r₂ om) =
        fun om ↦ (orderedRectOutFun W r₁_lo om * orderedRectOutFun W (orderedRectInit r₂) om) *
          W S_last om := by
      ext om; rw [hr₂_eq]; ring
    rw [hrew, hind'.integral_fun_mul_eq_mul_integral
      ((memLp_orderedRectOutFun hW r₁_lo).aestronglyMeasurable.mul
        (memLp_orderedRectOutFun hW (orderedRectInit r₂)).aestronglyMeasurable)
      (hW.memLp_two S_last).aestronglyMeasurable,
      hW.integral_eq_zero S_last hS_last_lp, mul_zero]
  have hterm2 : ∫ om, orderedRectOutFun W r₁_hi om * orderedRectOutFun W r₂ om ∂μ =
      (∫ om, orderedRectOutFun W (orderedRectInit r₁) om *
        orderedRectOutFun W (orderedRectInit r₂) om ∂μ) *
      (∫ u, rectKernel a₁ b₁ φ₁ u * S_last u ∂torusSpaceTimeMeasure 1) := by
    let ψ : Fin m' ⊕ Fin n' → ℝ × UnitAddTorus (Fin 1) → ℝ :=
      Sum.elim (fun k ↦ rectKernel (r₁.a k.castSucc) (r₁.b k.castSucc) (r₁.φ k.castSucc))
        (fun j ↦ rectKernel (r₂.a j.castSucc) (r₂.b j.castSucc) (r₂.φ j.castSucc))
    let η : Bool → ℝ × UnitAddTorus (Fin 1) → ℝ := fun b ↦ if b then S_last else R_hi
    have hψ_lp : ∀ s, MemLp (ψ s) 2 (torusSpaceTimeMeasure 1) := fun s ↦ by
      cases s with
      | inl k => exact memLp_rectKernel _ _ (r₁.hφ k.castSucc)
      | inr j => exact memLp_rectKernel _ _ (r₂.hφ j.castSucc)
    have hη_lp : ∀ t, MemLp (η t) 2 (torusSpaceTimeMeasure 1) := fun t ↦ by
      cases t <;> [exact hR_hi_lp; exact hS_last_lp]
    have hψ_orth : ∀ s t, ∫ z, ψ s z * η t z ∂torusSpaceTimeMeasure 1 = 0 := by
      intro s t
      have hmin_ge : ∀ z, rectKernel (min b₁ c) b₁ φ₁ z ≠ 0 → c < z.1 := fun z hz ↦ by
        by_contra hle_c
        have hzc : z.1 ≤ c := not_lt.mp hle_c
        apply hz
        simp only [rectKernel_apply]
        by_cases hbc : b₁ ≤ c
        · rw [min_eq_left hbc]; simp
        · rw [min_eq_right (le_of_not_ge hbc)]; simp [not_lt.mpr hzc]
      cases s with
      | inl k =>
        have hbk : r₁.b k.castSucc ≤ c :=
          (r₁.hord k.castSucc (Fin.last m') k.castSucc_lt_last).trans hle
        cases t with
        | true => exact rectKernel_disjoint_integral hbk _ _
        | false =>
          have h0 : ∀ z, ψ (Sum.inl k) z * R_hi z = 0 := fun z ↦ by
            by_contra hne
            have h1 : ψ (Sum.inl k) z ≠ 0 := fun h ↦ hne (by simp [h])
            have h2 : R_hi z ≠ 0 := fun h ↦ hne (by simp [h])
            have hle1 : z.1 ≤ r₁.b k.castSucc := by
              by_contra h; exact h1 (by simp [ψ, rectKernel_apply, h])
            linarith [hmin_ge z h2, hle1.trans hbk]
          simp only [η, Bool.false_eq_true, ↓reduceIte, h0]
          exact integral_zero _ _
      | inr j =>
        have hbj : r₂.b j.castSucc ≤ c :=
          r₂.hord j.castSucc (Fin.last n') j.castSucc_lt_last
        cases t with
        | true => exact rectKernel_disjoint_integral hbj _ _
        | false =>
          have h0 : ∀ z, ψ (Sum.inr j) z * R_hi z = 0 := fun z ↦ by
            by_contra hne
            have h1 : ψ (Sum.inr j) z ≠ 0 := fun h ↦ hne (by simp [h])
            have h2 : R_hi z ≠ 0 := fun h ↦ hne (by simp [h])
            have hle1 : z.1 ≤ r₂.b j.castSucc := by
              by_contra h; exact h1 (by simp [ψ, rectKernel_apply, h])
            linarith [hmin_ge z h2, hle1.trans hbj]
          simp only [η, Bool.false_eq_true, ↓reduceIte, h0]
          exact integral_zero _ _
    have hind := indepFun_whiteNoise_split hW ψ η hψ_lp hη_lp hψ_orth
    let Fpast : (Fin m' ⊕ Fin n' → ℝ) → ℝ :=
      fun u ↦ (∏ k : Fin m', u (Sum.inl k)) * (∏ j : Fin n', u (Sum.inr j))
    let Ffut : (Bool → ℝ) → ℝ := fun v ↦ v false * v true
    have hFpast_m : Measurable Fpast :=
      (Finset.measurable_prod _ fun k _ ↦ measurable_pi_apply (Sum.inl k)).mul
        (Finset.measurable_prod _ fun j _ ↦ measurable_pi_apply (Sum.inr j))
    have hFfut_m : Measurable Ffut :=
      (measurable_pi_apply false).mul (measurable_pi_apply true)
    have hind' : IndepFun (fun om ↦ orderedRectOutFun W (orderedRectInit r₁) om *
        orderedRectOutFun W (orderedRectInit r₂) om)
        (fun om ↦ W R_hi om * W S_last om) μ := hind.comp hFpast_m hFfut_m
    have hrew : (fun om ↦ orderedRectOutFun W r₁_hi om * orderedRectOutFun W r₂ om) =
        fun om ↦ (orderedRectOutFun W (orderedRectInit r₁) om *
          orderedRectOutFun W (orderedRectInit r₂) om) * (W R_hi om * W S_last om) := by
      ext om; rw [hhi_eq, hr₂_eq]; ring
    rw [hrew, hind'.integral_fun_mul_eq_mul_integral
      ((memLp_orderedRectOutFun hW (orderedRectInit r₁)).aestronglyMeasurable.mul
        (memLp_orderedRectOutFun hW (orderedRectInit r₂)).aestronglyMeasurable)
      ((hW.memLp_two R_hi).aestronglyMeasurable.mul (hW.memLp_two S_last).aestronglyMeasurable),
      hW.integral_mul_eq R_hi S_last hR_hi_lp hS_last_lp]
    congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [hR_eq, Pi.add_apply, add_mul]
    have hlo0 : R_lo u * S_last u = 0 := by
      simp only [R_lo, S_last, rectKernel_apply]
      split_ifs with h1 h2
      · linarith [h1.2.trans (min_le_right b₁ c), h2.1]
      · simp
      · simp
      · simp
    rw [hlo0, zero_add]
  rw [hterm1, zero_add, hterm2]

/-- Unified $L^2(\mu)$-isometry and cross-degree orthogonality for ordered white-noise
rectangles. -/
theorem integral_orderedRectOutFun_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {m n : ℕ} (r₁ : OrderedRect m) (r₂ : OrderedRect n) :
    ∫ om, orderedRectOutFun W r₁ om * orderedRectOutFun W r₂ om ∂μ =
      if h : m = n then
        ∏ k : Fin m, ∫ u, rectKernel (r₁.a k) (r₁.b k) (r₁.φ k) u *
          rectKernel (r₂.a (h ▸ k)) (r₂.b (h ▸ k)) (r₂.φ (h ▸ k)) u ∂torusSpaceTimeMeasure 1
      else 0 := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [orderedRectOutFun]
    | succ n' =>
      simp only [Nat.zero_ne_add_one, ↓reduceDIte]
      simpa [orderedRectOutFun] using integral_orderedRectOutFun_eq_zero hW (Nat.succ_pos n') r₂
  | succ m' ih =>
    cases n with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceDIte]
      simpa [orderedRectOutFun] using integral_orderedRectOutFun_eq_zero hW (Nat.succ_pos m') r₁
    | succ n' =>
      have hfactor : ∫ om, orderedRectOutFun W r₁ om * orderedRectOutFun W r₂ om ∂μ =
          (∫ om, orderedRectOutFun W (orderedRectInit r₁) om *
            orderedRectOutFun W (orderedRectInit r₂) om ∂μ) *
          (∫ u, rectKernel (r₁.a (Fin.last m')) (r₁.b (Fin.last m')) (r₁.φ (Fin.last m')) u *
            rectKernel (r₂.a (Fin.last n')) (r₂.b (Fin.last n')) (r₂.φ (Fin.last n')) u
            ∂torusSpaceTimeMeasure 1) := by
        rcases le_total (r₁.a (Fin.last m')) (r₂.a (Fin.last n')) with hle | hge
        · exact integral_orderedRectOutFun_mul_step hW r₁ r₂ hle
        · have hsym := integral_orderedRectOutFun_mul_step hW r₂ r₁ hge
          simp_rw [mul_comm (orderedRectOutFun W r₂ _),
            mul_comm (orderedRectOutFun W (orderedRectInit r₂) _),
            mul_comm (rectKernel (r₂.a _) _ _ _)] at hsym
          exact hsym
      rw [hfactor, ih (orderedRectInit r₁) (orderedRectInit r₂)]
      by_cases hmn : m' = n'
      · subst hmn
        simp only [↓reduceDIte, Fin.prod_univ_castSucc, orderedRectInit]
      · simp [hmn]

lemma inner_orderedRectOutLp_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {n : ℕ} (r₁ r₂ : OrderedRect n) :
    ⟪orderedRectOutLp hW n r₁, orderedRectOutLp hW n r₂⟫ =
      ⟪orderedRectLp n r₁, orderedRectLp n r₂⟫ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ om, ⟪orderedRectOutLp hW n r₁ om, orderedRectOutLp hW n r₂ om⟫ ∂μ =
      ∫ om, orderedRectOutFun W r₁ om * orderedRectOutFun W r₂ om ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [orderedRectOutLp_coeFn hW n r₁, orderedRectOutLp_coeFn hW n r₂] with om h1 h2
    simp only [h1, h2, Real.inner_apply]
  have h2 : ∫ z, ⟪orderedRectLp n r₁ z, orderedRectLp n r₂ z⟫ ∂orderedSimplexMeasure n =
      ∫ z, orderedRectFun r₁ z * orderedRectFun r₂ z ∂orderedSimplexMeasure n := by
    refine integral_congr_ae ?_
    filter_upwards [orderedRectLp_coeFn n r₁, orderedRectLp_coeFn n r₂] with z h1 h2
    simp only [h1, h2, Real.inner_apply]
  rw [h1, h2, integral_orderedRectOutFun_mul hW r₁ r₂, integral_orderedRectFun_mul r₁ r₂]
  simp

lemma inner_orderedRectOutLp_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {m n : ℕ} (hmn : m ≠ n) (r₁ : OrderedRect m) (r₂ : OrderedRect n) :
    ⟪orderedRectOutLp hW m r₁, orderedRectOutLp hW n r₂⟫ = 0 := by
  rw [L2.inner_def]
  have h1 : ∫ om, ⟪orderedRectOutLp hW m r₁ om, orderedRectOutLp hW n r₂ om⟫ ∂μ =
      ∫ om, orderedRectOutFun W r₁ om * orderedRectOutFun W r₂ om ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [orderedRectOutLp_coeFn hW m r₁, orderedRectOutLp_coeFn hW n r₂] with om h1 h2
    simp only [h1, h2, Real.inner_apply]
  rw [h1, integral_orderedRectOutFun_mul hW r₁ r₂]
  simp [hmn]

end OrderedRectangles

section OrderedWienerIntegral

private lemma orderedSimplex_subset_ratBoxes (n : ℕ) :
    orderedSimplex n ⊆ ⋃ b : {pq : (Fin n → ℚ) × (Fin n → ℚ) //
      (∀ k, pq.1 k < pq.2 k) ∧ (∀ i j : Fin n, i < j → pq.2 i ≤ pq.1 j)},
      Set.univ.pi fun k : Fin n ↦
        Ioc (b.1.1 k : ℝ) (b.1.2 k : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1))) := by
  intro z hz
  cases n with
  | zero =>
    refine mem_iUnion.mpr ⟨⟨⟨Fin.elim0, Fin.elim0⟩, fun k ↦ k.elim0, fun i ↦ i.elim0⟩, ?_⟩
    simp
  | succ m =>
    have hlow : ∃ q : ℚ, (q : ℝ) < (z 0).1 := exists_rat_lt (z 0).1
    have hhi : ∃ q : ℚ, (z (Fin.last m)).1 < (q : ℝ) := exists_rat_gt (z (Fin.last m)).1
    have hsep : ∀ k : Fin m, ∃ q : ℚ, (z k.castSucc).1 < (q : ℝ) ∧ (q : ℝ) < (z k.succ).1 :=
      fun k ↦ exists_rat_btwn (hz k.castSucc k.succ Fin.castSucc_lt_succ)
    obtain ⟨q₀, hq₀⟩ := hlow
    obtain ⟨qM, hqM⟩ := hhi
    choose r hr₁ hr₂ using hsep
    let p : Fin (m + 1) → ℚ := Fin.cases q₀ r
    let q : Fin (m + 1) → ℚ := Fin.lastCases qM r
    have hp_lt : ∀ k : Fin (m + 1), (p k : ℝ) < (z k).1 := fun k ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simpa [p] using hq₀
      · simpa [p] using hr₂ j
    have hq_gt : ∀ k : Fin (m + 1), (z k).1 < (q k : ℝ) := fun k ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simpa [q] using hqM
      · simpa [q] using hr₁ j
    have hpq_lt : ∀ k : Fin (m + 1), p k < q k := fun k ↦ by
      exact_mod_cast (hp_lt k).trans (hq_gt k)
    have hord : ∀ i j : Fin (m + 1), i < j → q i ≤ p j := by
      intro i j hij
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_of_lt_of_le hij (Fin.le_last j)))
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr
        (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i'.castSucc) hij))
      have hij' : i' ≤ j' := by
        have hlt : i'.1 < j'.1 + 1 := hij
        exact Nat.le_of_lt_succ hlt
      simp only [q, p, Fin.lastCases_castSucc, Fin.cases_succ]
      rcases eq_or_lt_of_le hij' with rfl | hlt
      · exact le_rfl
      · have h1 : (r i' : ℝ) < (z i'.succ).1 := hr₂ i'
        have h2 : (z i'.succ).1 ≤ (z j'.castSucc).1 := by
          have hle : i'.succ ≤ j'.castSucc := by
            change i'.1 + 1 ≤ j'.1; exact hlt
          rcases eq_or_lt_of_le hle with heq | hlt2
          · rw [heq]
          · exact (hz _ _ hlt2).le
        have h3 : (z j'.castSucc).1 < (r j' : ℝ) := hr₁ j'
        have : (r i' : ℝ) < (r j' : ℝ) := lt_of_lt_of_le h1 (h2.trans_lt h3).le
        exact le_of_lt (by exact_mod_cast this)
    refine mem_iUnion.mpr ⟨⟨⟨p, q⟩, hpq_lt, hord⟩, ?_⟩
    intro k _
    exact ⟨⟨hp_lt k, (hq_gt k).le⟩, mem_univ _⟩

/-- Finite linear combinations of `orderedRectLp n` are dense in $L^2(\Delta_n)$. -/
theorem denseRange_orderedRectSpan (n : ℕ) :
    DenseRange (Finsupp.linearCombination ℝ (orderedRectLp n)) := by
  rw [denseRange_iff_closure_range]
  have hcl : closure (range (Finsupp.linearCombination ℝ (orderedRectLp n))) =
      ((LinearMap.range (Finsupp.linearCombination ℝ (orderedRectLp n))).topologicalClosure :
        Set (Lp ℝ 2 (orderedSimplexMeasure n))) := rfl
  suffices htop :
      (LinearMap.range (Finsupp.linearCombination ℝ (orderedRectLp n))).topologicalClosure = ⊤ by
    rw [hcl, htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  have horth : ∀ r : OrderedRect n, ⟪orderedRectLp n r, g⟫ = 0 := fun r ↦ by
    have hmem : orderedRectLp n r ∈
        LinearMap.range (Finsupp.linearCombination ℝ (orderedRectLp n)) :=
      ⟨Finsupp.single r 1, by simp⟩
    exact (Submodule.mem_orthogonal _ g).mp hg _ hmem
  let μ_pi : Measure (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
    Measure.pi fun _ ↦ torusSpaceTimeMeasure 1
  let G : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ :=
    (Lp.memLp g).aestronglyMeasurable.mk g
  have hG_m : Measurable G := (Lp.memLp g).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hG_ae : (g : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ) =ᵐ[orderedSimplexMeasure n] G :=
    (Lp.memLp g).aestronglyMeasurable.ae_eq_mk
  have hG_lp : MemLp G 2 (orderedSimplexMeasure n) := (Lp.memLp g).ae_eq hG_ae
  have hG_orth : ∀ r : OrderedRect n,
      ∫ z, orderedRectFun r z * G z ∂orderedSimplexMeasure n = 0 := fun r ↦ by
    have h := horth r
    rw [L2.inner_def] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_orderedRectFun r).coeFn_toLp, hG_ae] with z hz1 hz2
    simp [orderedRectLp, hz1, hz2, mul_comm]
  let RatBox := {pq : (Fin n → ℚ) × (Fin n → ℚ) //
    (∀ k, pq.1 k < pq.2 k) ∧ (∀ i j : Fin n, i < j → pq.2 i ≤ pq.1 j)}
  let boxSet : RatBox → Set (Fin n → ℝ × UnitAddTorus (Fin 1)) := fun b ↦
    Set.univ.pi fun k : Fin n ↦
      Ioc (b.1.1 k : ℝ) (b.1.2 k : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
  have hbox_sub : ∀ b : RatBox, boxSet b ⊆ orderedSimplex n := fun b z hz i j hij ↦ by
    have hi := hz i (mem_univ i)
    have hj := hz j (mem_univ j)
    have hle : (b.1.2 i : ℝ) ≤ (b.1.1 j : ℝ) := by exact_mod_cast b.2.2 i j hij
    exact lt_of_le_of_lt (hi.1.2.trans hle) hj.1.1
  have hbox_null : ∀ b : RatBox, μ_pi ({z | G z ≠ 0} ∩ boxSet b) = 0 := fun b ↦ by
    let ν := μ_pi.restrict (boxSet b)
    have hbox_meas : MeasurableSet (boxSet b) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc.prod MeasurableSet.univ
    have hν_le : ν ≤ orderedSimplexMeasure n := Measure.restrict_mono (hbox_sub b) le_rfl
    have hν_fin : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.pi_pi]
      refine ENNReal.prod_lt_top fun k _ ↦ ?_
      change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) _ < ∞
      rw [Measure.prod_prod, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hG_int : Integrable G ν := (hG_lp.mono_measure hν_le).integrable one_le_two
    let fpos : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ := fun z ↦ max (G z) 0
    let fneg : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ := fun z ↦ max (-G z) 0
    have hfpos_int : Integrable fpos ν := hG_int.pos_part
    have hfneg_int : Integrable fneg ν := hG_int.neg.pos_part
    let μPos := ν.withDensity (fun z ↦ ENNReal.ofReal (fpos z))
    let μNeg := ν.withDensity (fun z ↦ ENNReal.ofReal (fneg z))
    let C_st := Set.image2 (· ×ˢ ·) {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S}
      {s : Set (UnitAddTorus (Fin 1)) | MeasurableSet s}
    have hC_st : MeasurableSpace.generateFrom C_st = Prod.instMeasurableSpace := by
      refine generateFrom_eq_prod
        ((borel_eq_generateFrom_Ioc ℝ).symm.trans BorelSpace.measurable_eq.symm)
        MeasurableSpace.generateFrom_measurableSet ?_ isCountablySpanning_measurableSet
      refine ⟨fun k : ℕ ↦ Ioc (-(k : ℝ) - 1) ((k : ℝ) + 1),
        fun k ↦ ⟨-(k : ℝ) - 1, (k : ℝ) + 1, by linarith, rfl⟩, ?_⟩
      ext x; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      rw [abs_lt] at hk
      exact ⟨k, by linarith, by linarith⟩
    have hC_st_span : IsCountablySpanning C_st := by
      refine ⟨fun k : ℕ ↦ Ioc (-(k : ℝ) - 1) ((k : ℝ) + 1) ×ˢ univ,
        fun k ↦ ⟨_, ⟨-(k : ℝ) - 1, (k : ℝ) + 1, by linarith, rfl⟩, univ,
          mem_ofPred.mpr MeasurableSet.univ, rfl⟩,
        ?_⟩
      ext ⟨x, y⟩; simp only [mem_iUnion, mem_prod, mem_Ioc, mem_univ, and_true, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      rw [abs_lt] at hk
      exact ⟨k, by linarith, by linarith⟩
    have hC_st_pi : IsPiSystem C_st := by
      refine IsPiSystem.prod ?_ MeasurableSpace.isPiSystem_measurableSet
      rintro _ ⟨l₁, u₁, _, rfl⟩ _ ⟨l₂, u₂, _, rfl⟩ hne
      rw [Ioc_inter_Ioc] at hne ⊢
      exact ⟨max l₁ l₂, min u₁ u₂, nonempty_Ioc.mp hne, rfl⟩
    let C := Set.univ.pi '' Set.univ.pi (fun _ : Fin n ↦ C_st)
    have hC_gen : (MeasurableSpace.pi : MeasurableSpace (Fin n → ℝ × UnitAddTorus (Fin 1))) =
        MeasurableSpace.generateFrom C := by
      have h := generateFrom_pi_eq (α := fun _ : Fin n ↦ ℝ × UnitAddTorus (Fin 1))
        (C := fun _ ↦ C_st) (fun _ ↦ hC_st_span)
      have hfun : (fun _ : Fin n ↦ MeasurableSpace.generateFrom C_st) =
          (fun _ : Fin n ↦ Prod.instMeasurableSpace) := funext fun _ ↦ hC_st
      rw [hfun] at h
      exact h
    have hC_pi : IsPiSystem C := IsPiSystem.pi fun _ ↦ hC_st_pi
    let B : ℕ → Set (Fin n → ℝ × UnitAddTorus (Fin 1)) := fun m ↦
      Set.univ.pi fun _ : Fin n ↦ Ioc (-(m : ℝ) - 1) ((m : ℝ) + 1) ×ˢ univ
    have hB_mem : ∀ m, B m ∈ C := fun m ↦
      ⟨fun _ ↦ Ioc (-(m : ℝ) - 1) ((m : ℝ) + 1) ×ˢ univ, fun _ _ ↦
        ⟨_, ⟨-(m : ℝ) - 1, (m : ℝ) + 1, by linarith, rfl⟩, univ,
          mem_ofPred.mpr MeasurableSet.univ, rfl⟩, rfl⟩
    have hB_univ : ⋃ m : ℕ, B m = univ := by
      ext z; simp only [mem_iUnion, B, mem_univ_pi, mem_prod, mem_Ioc, mem_univ, and_true, iff_true]
      obtain ⟨m, hm⟩ := exists_nat_gt (∑ k : Fin n, |(z k).1|)
      refine ⟨m, fun k ↦ ?_⟩
      have hle : |(z k).1| ≤ ∑ j : Fin n, |(z j).1| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j).1) (Finset.mem_univ k)
      have hlt : |(z k).1| < (m : ℝ) := hle.trans_lt hm
      rw [abs_lt] at hlt
      exact ⟨by linarith, by linarith⟩
    have hμPos_fin : ∀ m, μPos (B m) ≠ ∞ := fun m ↦ by
      have hmeas : MeasurableSet (B m) :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc.prod MeasurableSet.univ
      rw [withDensity_apply _ hmeas]
      refine ne_of_lt ((lintegral_mono_set (subset_univ _)).trans_lt ?_)
      rw [setLIntegral_univ]
      exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ le_max_right _ _)).mp hfpos_int.2
    have hμ_eq : μPos = μNeg := by
      refine Measure.ext_of_generateFrom_of_iUnion C B hC_gen hC_pi hB_univ hB_mem hμPos_fin ?_
      rintro E ⟨S, hS, rfl⟩
      have hS_ex : ∀ k : Fin n, ∃ l u : ℝ, ∃ s : Set (UnitAddTorus (Fin 1)),
          MeasurableSet s ∧ S k = Ioc l u ×ˢ s := fun k ↦ by
        rcases hS k (mem_univ k) with ⟨_, ⟨l, u, _, rfl⟩, s, hs, hEq⟩
        exact ⟨l, u, s, hs, hEq.symm⟩
      choose l u s hs hS_eq using hS_ex
      have hE_meas : MeasurableSet (Set.univ.pi S) :=
        MeasurableSet.univ_pi fun k ↦ by rw [hS_eq k]; exact measurableSet_Ioc.prod (hs k)
      rw [withDensity_apply _ hE_meas, withDensity_apply _ hE_meas,
        ← ofReal_integral_eq_lintegral_ofReal hfpos_int.integrableOn
          (.of_forall fun _ ↦ le_max_right _ _),
        ← ofReal_integral_eq_lintegral_ofReal hfneg_int.integrableOn
          (.of_forall fun _ ↦ le_max_right _ _)]
      congr 1
      have hdiff_zero : ∫ z in Set.univ.pi S, G z ∂ν = 0 := by
        rw [Measure.restrict_restrict hE_meas]
        let a' : Fin n → ℝ := fun k ↦ max (l k) (b.1.1 k)
        let b' : Fin n → ℝ := fun k ↦ min (u k) (b.1.2 k)
        have hinter : Set.univ.pi S ∩ boxSet b =
            Set.univ.pi fun k : Fin n ↦ Ioc (a' k) (b' k) ×ˢ s k := by
          ext z
          simp only [mem_inter_iff, mem_univ_pi, hS_eq, boxSet, mem_prod, mem_Ioc, mem_univ,
            and_true, a', b', max_lt_iff, le_min_iff]
          constructor
          · intro ⟨h1, h2⟩ k; exact ⟨⟨⟨(h1 k).1.1, (h2 k).1⟩, ⟨(h1 k).1.2, (h2 k).2⟩⟩, (h1 k).2⟩
          · intro h; exact ⟨fun k ↦ ⟨⟨(h k).1.1.1, (h k).1.2.1⟩, (h k).2⟩,
              fun k ↦ ⟨(h k).1.1.2, (h k).1.2.2⟩⟩
        rw [hinter]
        by_cases hemp : ∃ k : Fin n, b' k ≤ a' k
        · obtain ⟨k₀, hk₀⟩ := hemp
          have h0 : (Set.univ.pi fun k : Fin n ↦ Ioc (a' k) (b' k) ×ˢ s k) = ∅ := by
            ext z; simp only [mem_univ_pi, mem_prod, mem_Ioc, mem_empty_iff_false, iff_false,
              not_forall]
            exact ⟨k₀, fun h ↦ not_lt.mpr hk₀ (h.1.1.trans_le h.1.2)⟩
          rw [h0, setIntegral_empty]
        · push Not at hemp
          let r : OrderedRect n :=
            { a := a'
              b := b'
              φ := fun k ↦ (s k).indicator 1
              hab := fun k ↦ (hemp k).le
              hord := fun i j hij ↦ by
                have hbq : (b.1.2 i : ℝ) ≤ (b.1.1 j : ℝ) := by exact_mod_cast b.2.2 i j hij
                exact (min_le_right _ _).trans (hbq.trans (le_max_right _ _))
              hφ := fun k ↦ memLp_indicator_const 2 (hs k).nullMeasurableSet 1
                (Or.inr (measure_ne_top _ _)) }
          have hrect_ind : ∀ z, orderedRectFun r z =
              (Set.univ.pi fun k : Fin n ↦ Ioc (a' k) (b' k) ×ˢ s k).indicator 1 z := fun z ↦ by
            by_cases hz : z ∈ Set.univ.pi fun k : Fin n ↦ Ioc (a' k) (b' k) ×ˢ s k
            · rw [Set.indicator_of_mem hz, Pi.one_apply, orderedRectFun_apply]
              refine Finset.prod_eq_one fun k _ ↦ ?_
              have hk := hz k (mem_univ k)
              simp [r, rectKernel_apply, hk.1.1, hk.1.2, Set.indicator_of_mem hk.2]
            · rw [Set.indicator_of_notMem hz, orderedRectFun_apply]
              simp only [mem_univ_pi, mem_prod, mem_Ioc, not_forall] at hz
              obtain ⟨k₀, hk₀⟩ := hz
              refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
              simp only [r, rectKernel_apply]
              by_cases h1 : a' k₀ < (z k₀).1 ∧ (z k₀).1 ≤ b' k₀
              · have hns : (z k₀).2 ∉ s k₀ := fun h2 ↦ hk₀ ⟨h1, h2⟩
                simp [h1, Set.indicator_of_notMem hns]
              · simp [h1]
          have hmeas_set : MeasurableSet (Set.univ.pi fun k : Fin n ↦ Ioc (a' k) (b' k) ×ˢ s k) :=
            MeasurableSet.univ_pi fun k ↦ measurableSet_Ioc.prod (hs k)
          have hsub_simp : (Set.univ.pi fun k : Fin n ↦ Ioc (a' k) (b' k) ×ˢ s k) ⊆
              orderedSimplex n := by
            rw [← hinter]; exact inter_subset_right.trans (hbox_sub b)
          have h0 := hG_orth r
          rw [orderedSimplexMeasure, ← integral_indicator (measurableSet_orderedSimplex n)] at h0
          rw [← integral_indicator hmeas_set, ← h0]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ Set.univ.pi fun k : Fin n ↦ Ioc (a' k) (b' k) ×ˢ s k
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hsub_simp hz), hrect_ind z,
              Set.indicator_of_mem hz, Pi.one_apply, one_mul]
          · rw [Set.indicator_of_notMem hz]
            by_cases hzs : z ∈ orderedSimplex n
            · rw [Set.indicator_of_mem hzs, hrect_ind z, Set.indicator_of_notMem hz, zero_mul]
            · rw [Set.indicator_of_notMem hzs]
      have hsub : (fun z ↦ fpos z - fneg z) = G := by
        ext z; dsimp only [fpos, fneg]
        rcases le_total (G z) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      have hsub_int : ∫ z in Set.univ.pi S, fpos z ∂ν - ∫ z in Set.univ.pi S, fneg z ∂ν = 0 := by
        rw [← integral_sub hfpos_int.integrableOn hfneg_int.integrableOn]
        exact (integral_congr_ae (.of_forall fun z ↦ congrFun hsub z)).trans hdiff_zero
      exact sub_eq_zero.mp hsub_int
    have hpos_zero : ν {z | 0 < G z} = 0 := by
      have hm : MeasurableSet {z | 0 < G z} := measurableSet_lt measurable_const hG_m
      have heq := congrArg (fun m : Measure _ ↦ m {z | 0 < G z}) hμ_eq
      dsimp only [μPos, μNeg] at heq
      rw [withDensity_apply _ hm, withDensity_apply _ hm] at heq
      have hrhs : ∫⁻ z in {z | 0 < G z}, ENNReal.ofReal (fneg z) ∂ν = 0 := by
        refine (setLIntegral_eq_zero_iff hm (hG_m.neg.max measurable_const).ennreal_ofReal).mpr ?_
        refine .of_forall fun z hz ↦ ?_
        have hle : fneg z ≤ 0 := max_le (by linarith [mem_ofPred.mp hz]) le_rfl
        exact ENNReal.ofReal_eq_zero.mpr hle
      rw [hrhs] at heq
      have hae0 := (setLIntegral_eq_zero_iff hm
        (hG_m.max measurable_const).ennreal_ofReal).mp heq
      have hsub : {z | 0 < G z} ⊆ {z | z ∈ {w | 0 < G w} ∧ ENNReal.ofReal (fpos z) ≠ 0} := by
        intro z hz
        refine ⟨hz, ?_⟩
        have hgt : 0 < fpos z := lt_max_of_lt_left hz
        exact (ENNReal.ofReal_pos.mpr hgt).ne'
      refine measure_mono_null hsub ?_
      rw [ae_iff] at hae0
      refine measure_mono_null (fun z hz ↦ ?_) hae0
      intro h; exact hz.2 (h hz.1)
    have hneg_zero : ν {z | G z < 0} = 0 := by
      have hm : MeasurableSet {z | G z < 0} := measurableSet_lt hG_m measurable_const
      have heq := congrArg (fun m : Measure _ ↦ m {z | G z < 0}) hμ_eq
      dsimp only [μPos, μNeg] at heq
      rw [withDensity_apply _ hm, withDensity_apply _ hm] at heq
      have hlhs : ∫⁻ z in {z | G z < 0}, ENNReal.ofReal (fpos z) ∂ν = 0 := by
        refine (setLIntegral_eq_zero_iff hm (hG_m.max measurable_const).ennreal_ofReal).mpr ?_
        refine .of_forall fun z hz ↦ ?_
        have hle : fpos z ≤ 0 := max_le (le_of_lt (mem_ofPred.mp hz)) le_rfl
        exact ENNReal.ofReal_eq_zero.mpr hle
      rw [hlhs] at heq
      have hae0 := (setLIntegral_eq_zero_iff hm
        (hG_m.neg.max measurable_const).ennreal_ofReal).mp heq.symm
      have hsub : {z | G z < 0} ⊆ {z | z ∈ {w | G w < 0} ∧ ENNReal.ofReal (fneg z) ≠ 0} := by
        intro z hz
        refine ⟨hz, ?_⟩
        have hgt : 0 < fneg z := lt_max_of_lt_left (by linarith [mem_ofPred.mp hz])
        exact (ENNReal.ofReal_pos.mpr hgt).ne'
      refine measure_mono_null hsub ?_
      rw [ae_iff] at hae0
      refine measure_mono_null (fun z hz ↦ ?_) hae0
      intro h; exact hz.2 (h hz.1)
    have hne_sub : {z | G z ≠ 0} ⊆ {z | 0 < G z} ∪ {z | G z < 0} := fun z hz ↦
      (lt_or_gt_of_ne hz).symm
    have hne_meas : MeasurableSet {z | G z ≠ 0} :=
      (measurableSet_eq_fun hG_m measurable_const).compl
    have hν0 : ν {z | G z ≠ 0} = 0 :=
      measure_mono_null hne_sub (measure_union_null hpos_zero hneg_zero)
    rw [Measure.restrict_apply hne_meas] at hν0
    exact hν0
  have hG_zero : G =ᵐ[orderedSimplexMeasure n] 0 := by
    have hne_meas : MeasurableSet {z | G z ≠ 0} :=
      (measurableSet_eq_fun hG_m measurable_const).compl
    rw [Filter.EventuallyEq, ae_iff]
    change orderedSimplexMeasure n {z | G z ≠ 0} = 0
    rw [orderedSimplexMeasure, Measure.restrict_apply hne_meas]
    have hsub : {z | G z ≠ 0} ∩ orderedSimplex n ⊆ ⋃ b : RatBox, {z | G z ≠ 0} ∩ boxSet b := by
      intro z ⟨hz1, hz2⟩
      obtain ⟨b, hb⟩ := mem_iUnion.mp (orderedSimplex_subset_ratBoxes n hz2)
      exact mem_iUnion.mpr ⟨b, hz1, hb⟩
    exact measure_mono_null hsub (measure_iUnion_null hbox_null)
  apply Lp.ext
  filter_upwards [hG_ae, hG_zero, Lp.coeFn_zero ℝ 2 (orderedSimplexMeasure n)] with z h1 h2 h3
  rw [h1, h2, h3]

lemma norm_orderedRectOutLp_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (n : ℕ) (c : OrderedRect n →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (orderedRectOutLp hW n) c‖ =
      ‖Finsupp.linearCombination ℝ (orderedRectLp n) c‖ := by
  have hsq : ‖Finsupp.linearCombination ℝ (orderedRectOutLp hW n) c‖ ^ 2 =
      ‖Finsupp.linearCombination ℝ (orderedRectLp n) c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, inner_orderedRectOutLp_eq hW]
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1

/-- The ordered multiple Wiener–Itô integral $I_n^{\mathrm{ord}} : L^2(\Delta_n) \to_{\mathrm{iso}}
L^2(\mu)$ constructed by linear-isometry extension from ordered disjoint-time rectangles. -/
noncomputable def orderedWienerIntegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (n : ℕ) : Lp ℝ 2 (orderedSimplexMeasure n) →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearMap.extendOfIsometry (e := Finsupp.linearCombination ℝ (orderedRectLp n))
    (f := Finsupp.linearCombination ℝ (orderedRectOutLp hW n))
    (denseRange_orderedRectSpan n) (norm_orderedRectOutLp_sum hW n)

@[simp] lemma orderedWienerIntegral_orderedRectLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (n : ℕ) (r : OrderedRect n) :
    orderedWienerIntegral hW n (orderedRectLp n r) = orderedRectOutLp hW n r := by
  have h := LinearMap.extendOfIsometry_eq
    (e := Finsupp.linearCombination ℝ (orderedRectLp n))
    (f := Finsupp.linearCombination ℝ (orderedRectOutLp hW n))
    (denseRange_orderedRectSpan n) (norm_orderedRectOutLp_sum hW n) (Finsupp.single r 1)
  simpa [orderedWienerIntegral] using h

/-- Orthogonality of ordered Wiener chaoses of distinct degrees $m \neq n$. -/
theorem orderedWienerIntegral_inner_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {m n : ℕ} (hmn : m ≠ n)
    (f : Lp ℝ 2 (orderedSimplexMeasure m)) (g : Lp ℝ 2 (orderedSimplexMeasure n)) :
    ⟪orderedWienerIntegral hW m f, orderedWienerIntegral hW n g⟫ = 0 := by
  refine (denseRange_orderedRectSpan m).induction_on f
    (isClosed_eq ((orderedWienerIntegral hW m).continuous.inner continuous_const) continuous_const)
    fun c₁ ↦ ?_
  refine (denseRange_orderedRectSpan n).induction_on g
    (isClosed_eq (continuous_const.inner (orderedWienerIntegral hW n).continuous) continuous_const)
    fun c₂ ↦ ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right,
    orderedWienerIntegral_orderedRectLp, inner_orderedRectOutLp_eq_zero_of_ne hW hmn,
    mul_zero, Finset.sum_const_zero]

/-- Action of the degree-$0$ ordered Wiener integral on constants. -/
theorem orderedWienerIntegral_zero_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (c : ℝ) (hc : MemLp (fun _ : Fin 0 → ℝ × UnitAddTorus (Fin 1) ↦ c) 2
      (orderedSimplexMeasure 0)) :
    (orderedWienerIntegral hW 0 (hc.toLp _) : Ω → ℝ) =ᵐ[μ] fun _ ↦ c := by
  let r0 : OrderedRect 0 :=
    ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun i ↦ i.elim0, fun k ↦ k.elim0⟩
  have hrect_one : orderedRectFun r0 = fun _ ↦ (1 : ℝ) := by
    ext z; simp [orderedRectFun_apply]
  have hout_one : orderedRectOutFun W r0 = fun _ ↦ (1 : ℝ) := by
    ext om; simp [orderedRectOutFun_apply]
  have heq : hc.toLp _ = c • orderedRectLp 0 r0 := by
    apply Lp.ext
    filter_upwards [hc.coeFn_toLp, Lp.coeFn_smul c (orderedRectLp 0 r0),
      orderedRectLp_coeFn 0 r0] with z h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, hrect_one, mul_one]
  rw [heq, map_smul, orderedWienerIntegral_orderedRectLp]
  filter_upwards [Lp.coeFn_smul c (orderedRectOutLp hW 0 r0),
    orderedRectOutLp_coeFn hW 0 r0] with om h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, hout_one, mul_one]

/-- Integral of a positive-degree ordered Wiener integral vanishes. -/
theorem integral_orderedWienerIntegral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {n : ℕ} (hn : 0 < n) (f : Lp ℝ 2 (orderedSimplexMeasure n)) :
    ∫ om, orderedWienerIntegral hW n f om ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let r0 : OrderedRect 0 :=
    ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun i ↦ i.elim0, fun k ↦ k.elim0⟩
  have horth := orderedWienerIntegral_inner_eq_zero_of_ne hW hn.ne' f (orderedRectLp 0 r0)
  rw [orderedWienerIntegral_orderedRectLp, L2.inner_def] at horth
  rw [← horth]
  refine integral_congr_ae ?_
  filter_upwards [orderedRectOutLp_coeFn hW 0 r0] with om hom
  simp [hom, orderedRectOutFun_apply]

end OrderedWienerIntegral

end ProbabilityTheory.KpzColeHopf
