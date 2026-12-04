module

public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Statistics.Asymptotic.UStatisticMoment

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Data.Finset.Powerset
import TauCeti.Data.Finset.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Higher-Order Hoeffding Decomposition and Exact $U$-Statistic Variance Formula

Classical Hoeffding decomposition of symmetric square-integrable kernels, completely degenerate
(canonical) kernels, cross-subset $L^2$-orthogonality on i.i.d. paired samples, and Hoeffding's
exact finite-sample $U$-statistic variance expansion over orthogonal ANOVA components.

References: W. Hoeffding (1948), "A class of statistics with asymptotically normal distribution",
*Ann. Math. Statist.* 19, 293--325; R. J. Serfling (1980), *Approximation Theorems of
Mathematical Statistics*, Wiley, Chapter 5.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Canonical (Completely Degenerate) Kernels -/

section CanonicalKernels

private lemma integral_comp_mp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → E} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

/-- A kernel $h : (\mathrm{Fin}\,j \to \alpha) \to \mathbb{R}$ is *canonical* (completely
degenerate) with respect to $\mu$ if every one-coordinate conditional integral
$\int h(\mathrm{update}\,y\,k\,u)\,\mathrm{d}\mu(u)$ vanishes $\mu^{\otimes j}$-a.e. -/
def IsCanonicalKernel {j : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : (Fin j → α) → ℝ) : Prop :=
  ∀ (k : Fin j), ∀ᵐ (y : Fin j → α) ∂(Measure.pi fun _ : Fin j ↦ μ),
    ∫ u, h (Function.update y k u) ∂μ = 0

/-- Defining formula for `ProbabilityTheory.IsCanonicalKernel`. -/
theorem isCanonicalKernel_def {j : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : (Fin j → α) → ℝ) :
    IsCanonicalKernel μ h ↔
      ∀ (k : Fin j), ∀ᵐ (y : Fin j → α) ∂(Measure.pi fun _ : Fin j ↦ μ),
        ∫ u, h (Function.update y k u) ∂μ = 0 := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsCanonicalKernel`. -/
@[simp, grind =]
theorem isCanonicalKernel_iff {j : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : (Fin j → α) → ℝ} :
    IsCanonicalKernel μ h ↔
      ∀ (k : Fin j), ∀ᵐ (y : Fin j → α) ∂(Measure.pi fun _ : Fin j ↦ μ),
        ∫ u, h (Function.update y k u) ∂μ = 0 := Iff.rfl

/-- Every $0$-ary kernel is vacuously canonical. -/
theorem isCanonicalKernel_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : (Fin 0 → α) → ℝ) : IsCanonicalKernel μ h := fun k ↦ Fin.elim0 k

/-- Canonicality is invariant under $\mu^{\otimes j}$-almost-everywhere equality of kernels. -/
theorem IsCanonicalKernel.congr_ae {j : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h₁ h₂ : (Fin j → α) → ℝ} (hh₁ : IsCanonicalKernel μ h₁)
    (heq : h₁ =ᵐ[Measure.pi fun _ : Fin j ↦ μ] h₂) : IsCanonicalKernel μ h₂ := by
  intro k
  have hae := Measure.ae_ae_of_ae_prod
    ((TauCeti.measurePreserving_update_prod_pi (fun _ : Fin j ↦ μ) k).quasiMeasurePreserving.ae
      heq)
  filter_upwards [hh₁ k, hae] with y hy hyeq; rw [← integral_congr_ae hyeq, hy]

private lemma update_eq_insertNth_removeNth {m : ℕ} {α : Type*} (k : Fin (m + 1))
    (y : Fin (m + 1) → α) (u : α) :
    Function.update y k u = k.insertNth u (k.removeNth y) := by
  ext i; by_cases hi : i = k
  · subst hi; simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [Fin.insertNth_apply_succAbove, Fin.removeNth, hi]

private lemma ae_removeNth_iff {m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (k : Fin (m + 1)) (P : (Fin m → α) → Prop) :
    (∀ᵐ y : Fin (m + 1) → α ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ), P (k.removeNth y)) ↔
      ∀ᵐ x : Fin m → α ∂(Measure.pi fun _ : Fin m ↦ μ), P x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) k
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) k
  refine ⟨fun h ↦ ?_, fun h ↦ (measurePreserving_snd.comp hmp).quasiMeasurePreserving.ae h⟩
  have hprod : ∀ᵐ p : α × (Fin m → α) ∂(μ.prod (Measure.pi fun _ : Fin m ↦ μ)), P p.2 := by
    filter_upwards [hmp.symm.quasiMeasurePreserving.ae h] with p hp
    simpa [e, Fin.removeNth, Fin.succAbove] using hp
  exact (Measure.ae_ae_of_ae_prod hprod).exists.choose_spec

/-- For $j = m + 1$, canonicality is equivalent to vanishing of the marginal integral along every
coordinate insertion `k.insertNth`. -/
theorem isCanonicalKernel_succ_iff_insertNth {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (h : (Fin (m + 1) → α) → ℝ) :
    IsCanonicalKernel μ h ↔
      ∀ (k : Fin (m + 1)), ∀ᵐ (x : Fin m → α) ∂(Measure.pi fun _ : Fin m ↦ μ),
        ∫ u, h (k.insertNth u x) ∂μ = 0 := by
  refine forall_congr' fun k ↦ ?_; simp_rw [update_eq_insertNth_removeNth]
  exact ae_removeNth_iff μ k (fun x ↦ ∫ u, h (k.insertNth u x) ∂μ = 0)

/-- For a symmetric kernel on `Fin (m + 1) → α`, canonicality holds iff the last-coordinate
(`Fin.snoc`) marginal integral vanishes $\mu^{\otimes m}$-almost everywhere. -/
theorem isCanonicalKernel_succ_iff_snoc {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin (m + 1) → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) :
    IsCanonicalKernel μ h ↔
      ∀ᵐ (x : Fin m → α) ∂(Measure.pi fun _ : Fin m ↦ μ), ∫ u, h (Fin.snoc x u) ∂μ = 0 := by
  rw [isCanonicalKernel_succ_iff_insertNth]
  have hsnoc (x : Fin m → α) (u : α) :
      Fin.insertNth (α := fun _ ↦ α) (Fin.last m) u x = Fin.snoc x u := by
    ext i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [Fin.snoc_castSucc]
    · simp
  refine ⟨fun H ↦ by simpa only [hsnoc] using H (Fin.last m), fun H k ↦ ?_⟩
  let τ : Equiv.Perm (Fin (m + 1)) := (Fin.last m).cycleRange.trans k.cycleRange.symm
  have hperm (x : Fin m → α) (u : α) :
      Fin.snoc x u = (Fin.insertNth (α := fun _ ↦ α) k u x) ∘ τ := by
    ext j
    have hl : Fin.snoc (α := fun _ ↦ α) x u j =
        Fin.cons (α := fun _ ↦ α) u x ((Fin.last m).cycleRange j) := by
      rw [← hsnoc, ← Fin.insertNth_apply_cycleRange_symm (Fin.last m) u x
        ((Fin.last m).cycleRange j)]; simp
    exact hl.trans (by simp [τ])
  filter_upwards [H] with x hx
  simp_rw [show ∀ u, h (k.insertNth u x) = h (Fin.snoc x u) from
    fun u ↦ (hperm x u ▸ hh_sym τ (k.insertNth u x)).symm]; exact hx

/-- For a symmetric kernel on `Fin (m + 1) → α`, canonicality reduces to testing `Function.update`
at coordinate `0`. -/
theorem IsSymmetricKernel.isCanonicalKernel_iff_zero {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin (m + 1) → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) :
    IsCanonicalKernel μ h ↔
      ∀ᵐ (y : Fin (m + 1) → α) ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ),
        ∫ u, h (Function.update y 0 u) ∂μ = 0 := by
  refine ⟨fun H ↦ H 0, fun H k ↦ ?_⟩
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 k
  have heq : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ α) σ.symm) :
      (Fin (m + 1) → α) → Fin (m + 1) → α) = fun y ↦ y ∘ σ := by
    funext y; ext i
    simpa using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (m + 1) ↦ α) σ.symm y (σ i)
  have hmp : MeasurePreserving (fun y : Fin (m + 1) → α ↦ y ∘ σ)
      (Measure.pi fun _ : Fin (m + 1) ↦ μ) (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
    heq ▸ measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ μ) σ.symm
  filter_upwards [hmp.quasiMeasurePreserving.ae H] with y hy
  simp_rw [show ∀ u, h (Function.update y k u) = h (Function.update (y ∘ σ) 0 u) from fun u ↦ by
    rw [← hh_sym σ (Function.update y k u), Function.update_comp_equiv]; simp [σ]]; exact hy

/-- Every integrable canonical kernel of positive arity $j \ge 1$ has zero expectation under
$\mu^{\otimes j}$. -/
theorem IsCanonicalKernel.integral_eq_zero {j : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (hj : 1 ≤ j) {h : (Fin j → α) → ℝ}
    (hh_can : IsCanonicalKernel μ h) (hh_int : Integrable h (Measure.pi fun _ : Fin j ↦ μ)) :
    ∫ y, h y ∂(Measure.pi fun _ : Fin j ↦ μ) = 0 := by
  let k : Fin j := ⟨0, hj⟩
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin j ↦ μ) k
  have h1 : ∫ q : (Fin j → α) × α, h (Function.update q.1 k q.2)
      ∂((Measure.pi fun _ : Fin j ↦ μ).prod μ) =
      ∫ y, h y ∂(Measure.pi fun _ : Fin j ↦ μ) :=
    integral_comp_mp hmp hh_int.aestronglyMeasurable
  have hint : Integrable (fun q : (Fin j → α) × α ↦ h (Function.update q.1 k q.2))
      ((Measure.pi fun _ : Fin j ↦ μ).prod μ) :=
    hmp.integrable_comp_of_integrable hh_int
  rw [← h1, integral_prod _ hint]
  exact integral_eq_zero_of_ae (hh_can k)

end CanonicalKernels

/-! ### 2. Conditional Projections, Hoeffding Components, and Subset Möbius Inversion -/

section ProjectionsAndComponents

private def spliceFin {j r : ℕ} {α : Type*} (hjr : j ≤ r) (x : Fin j → α)
    (u : Fin (r - j) → α) : Fin r → α :=
  fun k ↦ if hk : (k : ℕ) < j then x ⟨k, hk⟩ else u ⟨(k : ℕ) - j, by omega⟩

private lemma spliceFin_eq_sumElim {j r : ℕ} {α : Type*} (hjr : j ≤ r) (x : Fin j → α)
    (u : Fin (r - j) → α) :
    spliceFin hjr x u =
      Sum.elim x u ∘ finSumFinEquiv.symm ∘ Fin.cast (Nat.add_sub_of_le hjr).symm := by
  ext k; simp only [spliceFin, Function.comp_apply]; split_ifs with hk
  · rw [show Fin.cast (Nat.add_sub_of_le hjr).symm k = Fin.castAdd (r - j) ⟨k, hk⟩ from
      Fin.ext rfl, finSumFinEquiv_symm_apply_castAdd]; rfl
  · have hge : j ≤ (k : ℕ) := Nat.le_of_not_lt hk
    rw [show Fin.cast (Nat.add_sub_of_le hjr).symm k =
      Fin.natAdd j ⟨(k : ℕ) - j, by omega⟩ from Fin.ext (Nat.add_sub_cancel' hge).symm,
      finSumFinEquiv_symm_apply_natAdd]; rfl

private def spliceFinMeasEquiv {j r : ℕ} {α : Type*} [MeasurableSpace α] (hjr : j ≤ r) :
    (Fin j → α) × (Fin (r - j) → α) ≃ᵐ (Fin r → α) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin (r - j) ↦ α)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ α)
      (finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hjr)).toEquiv))

private lemma spliceFinMeasEquiv_apply {j r : ℕ} {α : Type*} [MeasurableSpace α] (hjr : j ≤ r)
    (p : (Fin j → α) × (Fin (r - j) → α)) :
    spliceFinMeasEquiv hjr p = spliceFin hjr p.1 p.2 := by
  let e : Fin j ⊕ Fin (r - j) ≃ Fin r :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hjr)).toEquiv
  rw [spliceFin_eq_sumElim hjr p.1 p.2]; ext k
  have hk : spliceFinMeasEquiv hjr p (e (e.symm k)) = Sum.elim p.1 p.2 (e.symm k) := by
    change (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin (r - j) ↦ α)).symm p)
      (e (e.symm k)) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]; cases e.symm k <;> rfl
  simpa [e] using hk

private lemma measurePreserving_spliceFinMeasEquiv {j r : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (hjr : j ≤ r) :
    MeasurePreserving (spliceFinMeasEquiv (α := α) hjr)
      ((Measure.pi fun _ : Fin j ↦ μ).prod (Measure.pi fun _ : Fin (r - j) ↦ μ))
      (Measure.pi fun _ : Fin r ↦ μ) :=
  (measurePreserving_piCongrLeft (fun _ : Fin r ↦ μ)
      (finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hjr)).toEquiv)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin j ⊕ Fin (r - j) ↦ μ))

/-- Conditional projection $g_j(x) = \int a(x_0, \dots, x_{j - 1}, u_0, \dots, u_{r - j - 1})
\,\mathrm{d}\mu^{\otimes (r - j)}(u)$ for $j \le r$, and $0$ for $j > r$. -/
noncomputable def hoeffdingCondProj {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (j : ℕ) (x : Fin j → α) : ℝ :=
  if hjr : j ≤ r then
    ∫ u : Fin (r - j) → α,
      a (fun k : Fin r ↦ if hk : (k : ℕ) < j then x ⟨k, hk⟩ else u ⟨(k : ℕ) - j, by omega⟩)
      ∂(Measure.pi fun _ : Fin (r - j) ↦ μ)
  else 0

/-- Defining formula for `ProbabilityTheory.hoeffdingCondProj`. -/
theorem hoeffdingCondProj_def {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (j : ℕ) (x : Fin j → α) :
    hoeffdingCondProj μ a j x =
      if hjr : j ≤ r then
        ∫ u : Fin (r - j) → α,
          a (fun k : Fin r ↦ if hk : (k : ℕ) < j then x ⟨k, hk⟩ else u ⟨(k : ℕ) - j, by omega⟩)
          ∂(Measure.pi fun _ : Fin (r - j) ↦ μ)
      else 0 := by
  delta hoeffdingCondProj; rfl

private lemma hoeffdingCondProj_eq_spliceFin {r : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a : (Fin r → α) → ℝ) {j : ℕ} (hjr : j ≤ r) (x : Fin j → α) :
    hoeffdingCondProj μ a j x =
      ∫ u : Fin (r - j) → α, a (spliceFin hjr x u) ∂(Measure.pi fun _ : Fin (r - j) ↦ μ) := by
  rw [hoeffdingCondProj_def]; split_ifs; rfl

/-- For $j > r$, `hoeffdingCondProj` evaluates to $0$. -/
@[simp]
theorem hoeffdingCondProj_of_lt {r j : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (hrj : r < j) (x : Fin j → α) :
    hoeffdingCondProj μ a j x = 0 := by
  rw [hoeffdingCondProj_def]; split_ifs with h
  · exact absurd h (Nat.not_le_of_lt hrj)
  · rfl

/-- At $j = 0$, `hoeffdingCondProj` equals the full kernel expectation
$\int a\,\mathrm{d}\mu^{\otimes r}$. -/
@[simp]
theorem hoeffdingCondProj_zero {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (x : Fin 0 → α) :
    hoeffdingCondProj μ a 0 x = ∫ y, a y ∂(Measure.pi fun _ : Fin r ↦ μ) := by
  rw [hoeffdingCondProj_eq_spliceFin μ a (Nat.zero_le r)]
  simp_rw [show ∀ u : Fin (r - 0) → α, spliceFin (Nat.zero_le r) x u = u from fun u ↦ by
    ext k; simp [spliceFin]]; rfl

/-- At $r = m + 1$ and $j = 0$, `hoeffdingCondProj` coincides with `uStatMean`. -/
theorem hoeffdingCondProj_zero_eq_uStatMean {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a : (Fin (m + 1) → α) → ℝ) (x : Fin 0 → α) :
    hoeffdingCondProj μ a 0 x = uStatMean μ a := by rw [hoeffdingCondProj_zero, uStatMean_def]

/-- At $j = r$, `hoeffdingCondProj` reduces to the kernel evaluation $a(x)$. -/
@[simp]
theorem hoeffdingCondProj_self {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (x : Fin r → α) : hoeffdingCondProj μ a r x = a x := by
  rw [hoeffdingCondProj_eq_spliceFin μ a le_rfl]
  simp_rw [show ∀ u : Fin (r - r) → α, spliceFin le_rfl x u = x from fun u ↦ by
    ext k; simp [spliceFin, k.isLt]]
  have : IsEmpty (Fin (r - r)) := by rw [Nat.sub_self]; infer_instance
  rw [integral_const, Measure.real, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]

/-- At $r = m + 1$ and $j = 1$, `hoeffdingCondProj` equals the `Fin.cons` conditional integral. -/
theorem hoeffdingCondProj_one_eq_integral_finCons {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a : (Fin (m + 1) → α) → ℝ) (x : Fin 1 → α) :
    hoeffdingCondProj μ a 1 x =
      ∫ u, a (Fin.cons (x 0) u) ∂(Measure.pi fun _ : Fin m ↦ μ) := by
  rw [hoeffdingCondProj_eq_spliceFin μ a (by omega : 1 ≤ m + 1)]
  simp_rw [show ∀ u : Fin (m + 1 - 1) → α,
      spliceFin (by omega : 1 ≤ m + 1) x u = Fin.cons (x 0) u from fun u ↦ by
    ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩ <;> simp [spliceFin]]; rfl

/-- The order-$j$ Hoeffding ANOVA component
$a_j(x) = \sum_{S \subseteq \mathrm{Fin}\,j} (-1)^{j - |S|} g_{|S|}(x|_S)$. -/
noncomputable def hoeffdingComp {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (j : ℕ) (x : Fin j → α) : ℝ :=
  ∑ S : Finset (Fin j),
    (-1 : ℝ) ^ (j - S.card) * hoeffdingCondProj μ a S.card (x ∘ S.orderEmbOfFin rfl)

/-- Defining formula for `ProbabilityTheory.hoeffdingComp`. -/
theorem hoeffdingComp_def {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (j : ℕ) (x : Fin j → α) :
    hoeffdingComp μ a j x =
      ∑ S : Finset (Fin j),
        (-1 : ℝ) ^ (j - S.card) * hoeffdingCondProj μ a S.card (x ∘ S.orderEmbOfFin rfl) := by
  delta hoeffdingComp; rfl

private lemma hoeffdingCondProj_congr_fin {r k₁ k₂ : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a : (Fin r → α) → ℝ) (hk : k₁ = k₂)
    {x₁ : Fin k₁ → α} {x₂ : Fin k₂ → α} (hx : ∀ i : Fin k₁, x₁ i = x₂ (Fin.cast hk i)) :
    hoeffdingCondProj μ a k₁ x₁ = hoeffdingCondProj μ a k₂ x₂ := by
  subst hk; congr 1; ext i; exact hx i

private lemma hoeffdingComp_congr_fin {r k₁ k₂ : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a : (Fin r → α) → ℝ) (hk : k₁ = k₂)
    {x₁ : Fin k₁ → α} {x₂ : Fin k₂ → α} (hx : ∀ i : Fin k₁, x₁ i = x₂ (Fin.cast hk i)) :
    hoeffdingComp μ a k₁ x₁ = hoeffdingComp μ a k₂ x₂ := by
  subst hk; congr 1; ext i; exact hx i

private lemma orderEmbOfFin_univ_apply {j : ℕ} (i : Fin (Finset.univ : Finset (Fin j)).card) :
    (Finset.univ : Finset (Fin j)).orderEmbOfFin rfl i = Fin.cast (by simp) i :=
  DFunLike.congr_fun
    ((Finset.orderEmbOfFin_unique' (by simp) fun _ ↦ Finset.mem_univ _).symm :
      (Finset.univ : Finset (Fin j)).orderEmbOfFin rfl =
        (Fin.castOrderIso (by simp)).toOrderEmbedding) i

/-- At $j = 0$, `hoeffdingComp` equals the full expectation
$\int a\,\mathrm{d}\mu^{\otimes r}$. -/
@[simp]
theorem hoeffdingComp_zero {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (x : Fin 0 → α) :
    hoeffdingComp μ a 0 x = ∫ y, a y ∂(Measure.pi fun _ : Fin r ↦ μ) := by
  rw [hoeffdingComp_def, Finset.sum_eq_single (∅ : Finset (Fin 0))
    (fun S _ hS ↦ absurd (Subsingleton.elim S ∅) hS)
    (fun h ↦ absurd (Finset.mem_univ ∅) h)]
  rw [hoeffdingCondProj_congr_fin μ a Finset.card_empty (x₂ := Fin.elim0)
      (fun i ↦ Fin.elim0 (Fin.cast Finset.card_empty i)),
    Finset.card_empty, Nat.sub_self, pow_zero, one_mul, hoeffdingCondProj_zero]

/-- At $j = 1$, `hoeffdingComp μ a 1 x = g₁(x) - g₀(∅)`. -/
theorem hoeffdingComp_one {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (x : Fin 1 → α) :
    hoeffdingComp μ a 1 x = hoeffdingCondProj μ a 1 x - hoeffdingCondProj μ a 0 Fin.elim0 := by
  rw [hoeffdingComp_def,
    show (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} by decide,
    Finset.sum_pair (by decide)]
  rw [hoeffdingCondProj_congr_fin μ a Finset.card_empty (x₂ := Fin.elim0)
      (fun i ↦ Fin.elim0 (Fin.cast Finset.card_empty i)),
    hoeffdingCondProj_congr_fin μ a (Finset.card_fin 1) (x₂ := x) fun i ↦ by
      rw [Function.comp_apply, orderEmbOfFin_univ_apply]]
  rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin]
  norm_num; ring

/-- At $r = m + 1$ and $j = 1$, `hoeffdingComp` coincides with `uStatProj1`. -/
theorem hoeffdingComp_one_eq_uStatProj1 {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (a : (Fin (m + 1) → α) → ℝ) (x : Fin 1 → α) :
    hoeffdingComp μ a 1 x = uStatProj1 μ a (x 0) := by
  rw [hoeffdingComp_one, hoeffdingCondProj_one_eq_integral_finCons,
    hoeffdingCondProj_zero_eq_uStatMean, uStatProj1_eq_integral_finCons]

/-- Pairwise formula for the second-order Hoeffding component `hoeffdingComp μ a 2`. -/
theorem hoeffdingComp_two {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (x : Fin 2 → α) :
    hoeffdingComp μ a 2 x =
      hoeffdingCondProj μ a 2 x - hoeffdingCondProj μ a 1 ![x 0] -
        hoeffdingCondProj μ a 1 ![x 1] + hoeffdingCondProj μ a 0 Fin.elim0 := by
  rw [hoeffdingComp_def, show (Finset.univ : Finset (Finset (Fin 2))) =
    {∅, {0}, {1}, Finset.univ} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hsing (k : Fin 2) : hoeffdingCondProj μ a ({k} : Finset (Fin 2)).card
      (x ∘ ({k} : Finset (Fin 2)).orderEmbOfFin rfl) = hoeffdingCondProj μ a 1 ![x k] :=
    hoeffdingCondProj_congr_fin μ a (Finset.card_singleton k) (x₂ := ![x k]) fun i ↦ by
      have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
      subst hi0
      simp [Function.comp_apply,
        Finset.orderEmbOfFin_zero (s := ({k} : Finset (Fin 2))) rfl (by simp)]
  rw [hoeffdingCondProj_congr_fin μ a Finset.card_empty (x₂ := Fin.elim0)
      (fun i ↦ Fin.elim0 (Fin.cast Finset.card_empty i)),
    hsing 0, hsing 1, hoeffdingCondProj_congr_fin μ a (Finset.card_fin 2) (x₂ := x) fun i ↦ by
      rw [Function.comp_apply, orderEmbOfFin_univ_apply]]
  rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin]
  norm_num; ring

/-- Explicit bivariate Hoeffding component formula at $r = 2$. -/
theorem hoeffdingComp_two_fin_two {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin 2 → α) → ℝ) (x : Fin 2 → α) :
    hoeffdingComp μ a 2 x =
      a x - (∫ u, a ![x 0, u] ∂μ) - (∫ u, a ![x 1, u] ∂μ) +
        ∫ y, a y ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
  have h1 (t : α) : hoeffdingCondProj μ a 1 ![t] = ∫ u, a ![t, u] ∂μ := by
    rw [hoeffdingCondProj_one_eq_integral_finCons,
      show (fun u : Fin 1 → α ↦ a (Fin.cons (![t] 0) u)) =
        fun u ↦ a ![t, MeasurableEquiv.funUnique (Fin 1) α u] from funext fun u ↦ by
          congr 1; ext i; fin_cases i <;> simp [MeasurableEquiv.funUnique]]
    exact (measurePreserving_funUnique μ (Fin 1)).integral_comp' (fun u ↦ a ![t, u])
  rw [hoeffdingComp_two, hoeffdingCondProj_self, hoeffdingCondProj_zero, h1 (x 0), h1 (x 1)]

private noncomputable def powersetOrderEmbEquiv {k n : ℕ} (I : Finset (Fin n)) (hI : I.card = k) :
    Finset (Fin k) ≃ I.powerset where
  toFun U := ⟨U.map (I.orderEmbOfFin hI).toEmbedding, Finset.mem_powerset.mpr fun t ht ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht; exact Finset.orderEmbOfFin_mem I hI u⟩
  invFun S := S.1.preimage (I.orderEmbOfFin hI) (I.orderEmbOfFin hI).injective.injOn
  left_inv U := Finset.ext fun u ↦ by
    simp only [Finset.mem_preimage, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨v, hv, he⟩ ↦ (I.orderEmbOfFin hI).injective he ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  right_inv S := Subtype.ext <| Finset.ext fun t ↦ by
    simp only [Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨u, hu, he⟩ ↦ he ▸ hu, fun ht ↦ ?_⟩
    have htr : t ∈ Set.range (I.orderEmbOfFin hI) := by
      rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_powerset.mp S.2) ht
    obtain ⟨u, rfl⟩ := htr
    exact ⟨u, ht, rfl⟩

private lemma orderEmbOfFin_powersetOrderEmbEquiv {k n : ℕ} {I : Finset (Fin n)} (hI : I.card = k)
    (U : Finset (Fin k)) (i : Fin U.card) :
    (I.orderEmbOfFin hI) (U.orderEmbOfFin rfl i) =
      (powersetOrderEmbEquiv I hI U).1.orderEmbOfFin rfl
        (Fin.cast (Finset.card_map (I.orderEmbOfFin hI).toEmbedding (s := U)).symm i) := by
  have hS : (powersetOrderEmbEquiv I hI U).1.card = U.card :=
    Finset.card_map (I.orderEmbOfFin hI).toEmbedding
  have h1 : ((U.orderEmbOfFin rfl).trans (I.orderEmbOfFin hI)) =
      (powersetOrderEmbEquiv I hI U).1.orderEmbOfFin hS :=
    Finset.orderEmbOfFin_unique' hS fun u ↦ Finset.mem_map.mpr
      ⟨U.orderEmbOfFin rfl u, Finset.orderEmbOfFin_mem U rfl u, rfl⟩
  have h2 : ((Fin.castOrderIso hS.symm).toOrderEmbedding.trans
      ((powersetOrderEmbEquiv I hI U).1.orderEmbOfFin rfl)) =
      (powersetOrderEmbEquiv I hI U).1.orderEmbOfFin hS :=
    (Finset.orderEmbOfFin_unique' hS fun v ↦
      Finset.orderEmbOfFin_mem (powersetOrderEmbEquiv I hI U).1 rfl (Fin.cast hS.symm v)).symm
  simpa using DFunLike.congr_fun (h1.trans h2.symm) i

/-- Pointwise subset Möbius reconstruction: summing `hoeffdingComp μ a |S|` over all subsets
$S \subseteq \mathrm{Fin}\,j$ recovers `hoeffdingCondProj μ a j x`. -/
theorem sum_hoeffdingComp_eq_hoeffdingCondProj {r : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a : (Fin r → α) → ℝ) (j : ℕ) (x : Fin j → α) :
    (∑ S : Finset (Fin j), hoeffdingComp μ a S.card (x ∘ S.orderEmbOfFin rfl)) =
      hoeffdingCondProj μ a j x := by
  have heq (S : Finset (Fin j)) :
      hoeffdingComp μ a S.card (x ∘ S.orderEmbOfFin rfl) =
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
          hoeffdingCondProj μ a T.card (x ∘ T.orderEmbOfFin rfl) := by
    rw [hoeffdingComp_def, ← Finset.sum_coe_sort S.powerset]
    refine Fintype.sum_equiv (powersetOrderEmbEquiv S rfl) _ _ fun U ↦ ?_
    have hcard : (powersetOrderEmbEquiv S rfl U).1.card = U.card :=
      Finset.card_map (S.orderEmbOfFin rfl).toEmbedding
    congr 1
    · rw [hcard]
    · exact hoeffdingCondProj_congr_fin μ a hcard.symm fun i ↦
        congrArg x (orderEmbOfFin_powersetOrderEmbEquiv rfl U i)
  simp_rw [heq]
  have hpair : ∑ S : Finset (Fin j), ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
        hoeffdingCondProj μ a T.card (x ∘ T.orderEmbOfFin rfl) =
      ∑ T : Finset (Fin j), (∑ S ∈ Finset.Icc T Finset.univ, (-1 : ℝ) ^ (S.card - T.card)) *
        hoeffdingCondProj μ a T.card (x ∘ T.orderEmbOfFin rfl) := by
    rw [Finset.sum_sigma' (Finset.univ : Finset (Finset (Fin j)))
      (fun S : Finset (Fin j) ↦ S.powerset)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma' (Finset.univ : Finset (Finset (Fin j)))
      (fun T : Finset (Fin j) ↦ Finset.Icc T Finset.univ)]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, Finset.mem_Icc,
          true_and] at hp ⊢; exact ⟨hp, Finset.subset_univ _⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨T, S⟩ hTS ↦ ⟨⟨S, T⟩, by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc, true_and] at hTS ⊢
        exact Finset.mem_powerset.mpr hTS.1, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hpair]
  simp_rw [Finset.sum_Icc_neg_one_pow_card_sub_card_left, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hoeffdingCondProj_congr_fin μ a (Finset.card_fin j) fun i ↦ by
    rw [Function.comp_apply, orderEmbOfFin_univ_apply]

/-- Recursive characterization: `hoeffdingComp μ a j x` equals `hoeffdingCondProj μ a j x` minus
the sum of all strictly lower-order components `hoeffdingComp μ a |S| (x|_S)`. -/
theorem hoeffdingComp_eq_sub_sum {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (j : ℕ) (x : Fin j → α) :
    hoeffdingComp μ a j x = hoeffdingCondProj μ a j x -
      ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset.erase Finset.univ,
        hoeffdingComp μ a S.card (x ∘ S.orderEmbOfFin rfl) := by
  have hsum := sum_hoeffdingComp_eq_hoeffdingCondProj μ a j x
  rw [show (Finset.univ : Finset (Finset (Fin j))) = (Finset.univ : Finset (Fin j)).powerset by
    ext S; simp] at hsum
  have htop : hoeffdingComp μ a (Finset.univ : Finset (Fin j)).card
      (x ∘ (Finset.univ : Finset (Fin j)).orderEmbOfFin rfl) = hoeffdingComp μ a j x :=
    hoeffdingComp_congr_fin μ a (Finset.card_fin j) fun i ↦ by
      rw [Function.comp_apply, orderEmbOfFin_univ_apply]
  rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Subset.refl _)), htop]; ring

/-- Full-arity Hoeffding ANOVA decomposition: $a(x) = \sum_{S \subseteq \mathrm{Fin}\,r}
a_{|S|}(x|_S)$ for every $x : \mathrm{Fin}\,r \to \alpha$. -/
theorem sum_hoeffdingComp_self {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : (Fin r → α) → ℝ) (x : Fin r → α) :
    (∑ S : Finset (Fin r), hoeffdingComp μ a S.card (x ∘ S.orderEmbOfFin rfl)) = a x := by
  rw [sum_hoeffdingComp_eq_hoeffdingCondProj, hoeffdingCondProj_self]

/-- Subset-of-`Fin n` Hoeffding ANOVA expansion: for any $I \subseteq \mathrm{Fin}\,n$ with
$|I| = r$ and $X : \mathrm{Fin}\,n \to \alpha$, $\sum_{S \subseteq I} a_{|S|}(X|_S) = a(X|_I)$. -/
theorem sum_powerset_hoeffdingComp_eq {r n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a : (Fin r → α) → ℝ) {I : Finset (Fin n)} (hI : I.card = r)
    (X : Fin n → α) :
    (∑ S ∈ I.powerset, hoeffdingComp μ a S.card (X ∘ S.orderEmbOfFin rfl)) =
      a (X ∘ I.orderEmbOfFin hI) := by
  rw [← sum_hoeffdingComp_self μ a (X ∘ I.orderEmbOfFin hI), ← Finset.sum_coe_sort I.powerset]
  refine (Fintype.sum_equiv (powersetOrderEmbEquiv I hI) _ _ fun U ↦ ?_).symm
  exact hoeffdingComp_congr_fin μ a
    (Finset.card_map (I.orderEmbOfFin hI).toEmbedding (s := U)).symm fun i ↦
    congrArg X (orderEmbOfFin_powersetOrderEmbEquiv hI U i)

end ProjectionsAndComponents

/-! ### 3. Symmetry, Measurability, $L^2$ Regularity, and Canonicality -/

section RegularityAndCanonicality

private lemma perm_spliceFin_symm_eq {j r : ℕ} {α : Type*} (hjr : j ≤ r) (σ : Equiv.Perm (Fin j))
    (x : Fin j → α) (u : Fin (r - j) → α) :
    ∃ τ : Equiv.Perm (Fin r), spliceFin hjr (x ∘ σ) u = (spliceFin hjr x u) ∘ τ := by
  let emb : Fin r ≃ Fin j ⊕ Fin (r - j) :=
    (Fin.castOrderIso (Nat.add_sub_of_le hjr).symm).toEquiv.trans finSumFinEquiv.symm
  let τ : Equiv.Perm (Fin r) :=
    emb.trans ((Equiv.sumCongr σ (Equiv.refl (Fin (r - j)))).trans emb.symm)
  refine ⟨τ, ?_⟩
  rw [spliceFin_eq_sumElim hjr (x ∘ σ) u, spliceFin_eq_sumElim hjr x u]; ext k
  change Sum.elim (x ∘ σ) u (emb k) = Sum.elim x u (emb (τ k))
  rw [show emb (τ k) = Equiv.sumCongr σ (Equiv.refl (Fin (r - j))) (emb k) by simp [τ]]
  cases emb k <;> rfl

/-- Symmetry preservation: if $a$ is symmetric, then `hoeffdingCondProj μ a j` is symmetric. -/
theorem IsSymmetricKernel.hoeffdingCondProj {r : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {a : (Fin r → α) → ℝ} (ha : IsSymmetricKernel a) (j : ℕ) :
    IsSymmetricKernel (hoeffdingCondProj μ a j) := by
  intro σ x; by_cases hjr : j ≤ r
  · rw [hoeffdingCondProj_eq_spliceFin μ a hjr, hoeffdingCondProj_eq_spliceFin μ a hjr]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    obtain ⟨τ, hτ⟩ := perm_spliceFin_symm_eq hjr σ x u; dsimp only; rw [hτ, ha τ]
  · simp [hoeffdingCondProj_of_lt μ a (Nat.lt_of_not_ge hjr)]

/-- Symmetry preservation: if $a$ is symmetric, then `hoeffdingComp μ a j` is symmetric. -/
theorem IsSymmetricKernel.hoeffdingComp {r : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {a : (Fin r → α) → ℝ} (ha : IsSymmetricKernel a) (j : ℕ) :
    IsSymmetricKernel (hoeffdingComp μ a j) := by
  intro σ x; rw [hoeffdingComp_def, hoeffdingComp_def]
  let Φ : Finset (Fin j) ≃ Finset (Fin j) :=
    ⟨fun S ↦ S.map σ.toEmbedding, fun T ↦ T.map σ.symm.toEmbedding,
     fun S ↦ by ext i; simp, fun T ↦ by ext i; simp⟩
  refine Fintype.sum_equiv Φ _ _ fun S ↦ ?_
  have hcard : (Φ S).card = S.card := Finset.card_map σ.toEmbedding
  congr 1; · rw [hcard]
  · let e₁ : Fin S.card ≃ Φ S :=
      Equiv.ofBijective (fun i ↦ ⟨σ (S.orderEmbOfFin rfl i),
        Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem S rfl i, rfl⟩⟩)
        ⟨fun _ _ h ↦ (S.orderEmbOfFin rfl).injective (σ.injective (congrArg Subtype.val h)),
         fun ⟨t, ht⟩ ↦ by
           simp only [Φ, Equiv.coe_fn_mk, Finset.mem_map, Equiv.coe_toEmbedding] at ht
           rcases ht with ⟨s, hs, rfl⟩
           have hsr : s ∈ Set.range (S.orderEmbOfFin rfl) := by
             rw [Finset.range_orderEmbOfFin]; exact hs
           rcases hsr with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩
    let e₂ : Fin (Φ S).card ≃ Φ S := ((Φ S).orderIsoOfFin rfl).toEquiv
    let ρ : Equiv.Perm (Fin (Φ S).card) := ((Fin.castOrderIso hcard).toEquiv.trans e₁).trans e₂.symm
    have hcomp : ((x ∘ σ) ∘ S.orderEmbOfFin rfl) =
        ((x ∘ (Φ S).orderEmbOfFin rfl) ∘ ρ) ∘ (Fin.cast hcard.symm) := by
      ext i
      have hval : (Φ S).orderEmbOfFin rfl (e₂.symm (e₁ i)) = σ (S.orderEmbOfFin rfl i) :=
        congrArg Subtype.val (e₂.apply_symm_apply (e₁ i))
      have hr : ρ (Fin.cast hcard.symm i) = e₂.symm (e₁ i) := by simp [ρ]
      simp only [Function.comp_apply, hr, hval]
    rw [← ha.hoeffdingCondProj μ (Φ S).card ρ (x ∘ (Φ S).orderEmbOfFin rfl)]
    exact hoeffdingCondProj_congr_fin μ a hcard.symm fun i ↦ congrFun hcomp i

/-- Measurability of the conditional projection `hoeffdingCondProj μ a j` for measurable `a`. -/
theorem Measurable.hoeffdingCondProj {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {a : (Fin r → α) → ℝ} (ha : Measurable a) (j : ℕ) :
    Measurable (hoeffdingCondProj μ a j) := by
  by_cases hjr : j ≤ r
  · have hsm : StronglyMeasurable (fun p : (Fin j → α) × (Fin (r - j) → α) ↦
        a (spliceFin hjr p.1 p.2)) := by
      simp_rw [← spliceFinMeasEquiv_apply hjr]
      exact (ha.comp (spliceFinMeasEquiv hjr).measurable).stronglyMeasurable
    simpa only [← hoeffdingCondProj_eq_spliceFin μ a hjr] using
      (hsm.integral_prod_right' (ν := Measure.pi fun _ : Fin (r - j) ↦ μ)).measurable
  · rw [show ProbabilityTheory.hoeffdingCondProj μ a j = fun _ ↦ 0 from
      funext fun x ↦ hoeffdingCondProj_of_lt μ a (Nat.lt_of_not_ge hjr) x]; exact measurable_const

/-- Measurability of the Hoeffding component `hoeffdingComp μ a j` for measurable `a`. -/
theorem Measurable.hoeffdingComp {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {a : (Fin r → α) → ℝ} (ha : Measurable a) (j : ℕ) :
    Measurable (hoeffdingComp μ a j) := by
  rw [show ProbabilityTheory.hoeffdingComp μ a j = fun x ↦ ∑ S : Finset (Fin j),
      (-1 : ℝ) ^ (j - S.card) *
        ProbabilityTheory.hoeffdingCondProj μ a S.card (x ∘ S.orderEmbOfFin rfl) from
    funext fun x ↦ hoeffdingComp_def μ a j x]
  exact Finset.measurable_fun_sum Finset.univ fun S _ ↦ measurable_const.mul
    ((Measurable.hoeffdingCondProj μ ha S.card).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (S.orderEmbOfFin rfl i)))

private lemma aestronglyMeasurable_hoeffdingCondProj {r : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {a : (Fin r → α) → ℝ}
    (ha : AEStronglyMeasurable a (Measure.pi fun _ : Fin r ↦ μ)) (j : ℕ) :
    AEStronglyMeasurable (hoeffdingCondProj μ a j) (Measure.pi fun _ : Fin j ↦ μ) := by
  by_cases hjr : j ≤ r
  · have ha' : AEStronglyMeasurable
        (fun p : (Fin j → α) × (Fin (r - j) → α) ↦ a (spliceFin hjr p.1 p.2))
        ((Measure.pi fun _ : Fin j ↦ μ).prod (Measure.pi fun _ : Fin (r - j) ↦ μ)) := by
      simp_rw [← spliceFinMeasEquiv_apply hjr]
      exact ha.comp_measurePreserving (measurePreserving_spliceFinMeasEquiv (α := α) μ hjr)
    simpa only [← hoeffdingCondProj_eq_spliceFin μ a hjr] using ha'.integral_prod_right'
  · rw [show ProbabilityTheory.hoeffdingCondProj μ a j = fun _ ↦ 0 from
      funext fun x ↦ hoeffdingCondProj_of_lt μ a (Nat.lt_of_not_ge hjr) x]
    exact aestronglyMeasurable_const

/-- Integrability of `hoeffdingCondProj μ a j` under $\mu^{\otimes j}$ when $a$ is integrable
under $\mu^{\otimes r}$. -/
theorem Integrable.hoeffdingCondProj {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {a : (Fin r → α) → ℝ}
    (ha : Integrable a (Measure.pi fun _ : Fin r ↦ μ)) (j : ℕ) :
    Integrable (hoeffdingCondProj μ a j) (Measure.pi fun _ : Fin j ↦ μ) := by
  by_cases hjr : j ≤ r
  · have hint : Integrable
        (fun p : (Fin j → α) × (Fin (r - j) → α) ↦ a (spliceFin hjr p.1 p.2))
        ((Measure.pi fun _ : Fin j ↦ μ).prod (Measure.pi fun _ : Fin (r - j) ↦ μ)) := by
      simp_rw [← spliceFinMeasEquiv_apply hjr]
      exact (measurePreserving_spliceFinMeasEquiv (α := α) μ hjr).integrable_comp_of_integrable ha
    simpa only [← hoeffdingCondProj_eq_spliceFin μ a hjr] using hint.integral_prod_left
  · rw [show ProbabilityTheory.hoeffdingCondProj μ a j = fun _ ↦ 0 from
      funext fun x ↦ hoeffdingCondProj_of_lt μ a (Nat.lt_of_not_ge hjr) x]
    exact integrable_zero _ _ _

/-- Integrability of `hoeffdingComp μ a j` under $\mu^{\otimes j}$ when $a$ is integrable
under $\mu^{\otimes r}$. -/
theorem Integrable.hoeffdingComp {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {a : (Fin r → α) → ℝ}
    (ha : Integrable a (Measure.pi fun _ : Fin r ↦ μ)) (j : ℕ) :
    Integrable (hoeffdingComp μ a j) (Measure.pi fun _ : Fin j ↦ μ) := by
  rw [show ProbabilityTheory.hoeffdingComp μ a j = fun x ↦ ∑ S : Finset (Fin j),
      (-1 : ℝ) ^ (j - S.card) *
        ProbabilityTheory.hoeffdingCondProj μ a S.card (x ∘ S.orderEmbOfFin rfl) from
    funext fun x ↦ hoeffdingComp_def μ a j x]
  exact integrable_finsetSum Finset.univ fun S _ ↦ Integrable.const_mul
    ((TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin j ↦ μ)
      (S.orderEmbOfFin rfl).toEmbedding).integrable_comp_of_integrable
        (Integrable.hoeffdingCondProj μ ha S.card)) _

/-- $L^2$-regularity of `hoeffdingCondProj μ a j` under $\mu^{\otimes j}$ when $a \in
L^2(\mu^{\otimes r})$. -/
theorem MemLp.hoeffdingCondProj {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {a : (Fin r → α) → ℝ}
    (ha : MemLp a 2 (Measure.pi fun _ : Fin r ↦ μ)) (j : ℕ) :
    MemLp (hoeffdingCondProj μ a j) 2 (Measure.pi fun _ : Fin j ↦ μ) := by
  by_cases hjr : j ≤ r
  · have ha2 : MemLp
        (fun p : (Fin j → α) × (Fin (r - j) → α) ↦ a (spliceFin hjr p.1 p.2)) 2
        ((Measure.pi fun _ : Fin j ↦ μ).prod (Measure.pi fun _ : Fin (r - j) ↦ μ)) := by
      simp_rw [← spliceFinMeasEquiv_apply hjr]
      exact ha.comp_measurePreserving (measurePreserving_spliceFinMeasEquiv (α := α) μ hjr)
    have hsm := aestronglyMeasurable_hoeffdingCondProj μ ha.aestronglyMeasurable j
    refine (memLp_two_iff_integrable_sq hsm).mpr <|
      ha2.integrable_sq.integral_prod_left.mono' (hsm.pow 2) ?_
    filter_upwards [(ha2.integrable one_le_two).prod_right_ae,
      ha2.integrable_sq.prod_right_ae] with x hxi hxsq
    rw [hoeffdingCondProj_eq_spliceFin μ a hjr, Real.norm_of_nonneg (sq_nonneg _)]
    have hv := variance_nonneg (fun u ↦ a (spliceFin hjr x u)) (Measure.pi fun _ : Fin (r - j) ↦ μ)
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq hxi.aestronglyMeasurable).mpr hxsq)] at hv
    simpa only [Pi.pow_apply, sub_nonneg] using hv
  · rw [show ProbabilityTheory.hoeffdingCondProj μ a j = fun _ ↦ 0 from
      funext fun x ↦ hoeffdingCondProj_of_lt μ a (Nat.lt_of_not_ge hjr) x]; exact memLp_const 0

/-- $L^2$-regularity of `hoeffdingComp μ a j` under $\mu^{\otimes j}$ when $a \in
L^2(\mu^{\otimes r})$. -/
theorem MemLp.hoeffdingComp {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {a : (Fin r → α) → ℝ}
    (ha : MemLp a 2 (Measure.pi fun _ : Fin r ↦ μ)) (j : ℕ) :
    MemLp (hoeffdingComp μ a j) 2 (Measure.pi fun _ : Fin j ↦ μ) := by
  rw [show ProbabilityTheory.hoeffdingComp μ a j = fun x ↦ ∑ S : Finset (Fin j),
      (-1 : ℝ) ^ (j - S.card) *
        ProbabilityTheory.hoeffdingCondProj μ a S.card (x ∘ S.orderEmbOfFin rfl) from
    funext fun x ↦ hoeffdingComp_def μ a j x]
  exact memLp_finsetSum Finset.univ fun S _ ↦ MemLp.const_mul
    ((MemLp.hoeffdingCondProj μ ha S.card).comp_measurePreserving
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin j ↦ μ)
        (S.orderEmbOfFin rfl).toEmbedding)) _

private lemma insert_orderEmb_eq_snoc_comp {j : ℕ} {α : Type*} (k : Fin j) {S : Finset (Fin j)}
    (hkS : k ∉ S) (y : Fin j → α) (u : α) :
    ∃ (σ : Equiv.Perm (Fin (S.card + 1))),
      ((Function.update y k u) ∘ (insert k S).orderEmbOfFin (Finset.card_insert_of_notMem hkS)) ∘
        σ = Fin.snoc (y ∘ S.orderEmbOfFin rfl) u := by
  let T := insert k S; have hT : T.card = S.card + 1 := Finset.card_insert_of_notMem hkS
  let f : Fin (S.card + 1) → Fin j := Fin.snoc (S.orderEmbOfFin rfl) k
  have hf_inj : Function.Injective f := fun a b h ↦ by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · simp only [f, Fin.snoc_castSucc] at h
      exact congrArg Fin.castSucc ((S.orderEmbOfFin rfl).injective h)
    · simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at h
      exact absurd (h ▸ Finset.orderEmbOfFin_mem S rfl a') hkS
    · simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at h
      exact absurd (h.symm ▸ Finset.orderEmbOfFin_mem S rfl b') hkS
    · rfl
  have hf_mem : ∀ i, f i ∈ T := fun i ↦ by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · simp only [f, Fin.snoc_castSucc]
      exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem S rfl i')
    · simp only [f, Fin.snoc_last]
      exact Finset.mem_insert_self k S
  let e₁ : Fin (S.card + 1) ≃ T :=
    Equiv.ofBijective (fun i ↦ ⟨f i, hf_mem i⟩) ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h),
      fun ⟨t, ht⟩ ↦ by
        rcases Finset.mem_insert.mp ht with rfl | htS
        · exact ⟨Fin.last S.card, Subtype.ext (by simp [f])⟩
        · have hsr : t ∈ Set.range (S.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact htS
          obtain ⟨i', hi'⟩ := hsr
          exact ⟨Fin.castSucc i', Subtype.ext (by simp [f, hi'])⟩⟩
  let e₂ : Fin (S.card + 1) ≃ T := (T.orderIsoOfFin hT).toEquiv
  refine ⟨e₁.trans e₂.symm, ?_⟩; ext i
  have hval : (insert k S).orderEmbOfFin hT ((e₁.trans e₂.symm) i) = f i := by
    change (e₂ (e₂.symm (e₁ i))).1 = f i; rw [e₂.apply_symm_apply]; rfl
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · have hne : S.orderEmbOfFin rfl i' ≠ k := fun h ↦ hkS (h ▸ Finset.orderEmbOfFin_mem S rfl i')
    simp only [Function.comp_apply, Fin.snoc_castSucc]
    rw [hval]; dsimp only [f]; rw [Fin.snoc_castSucc, Function.update_of_ne hne]
  · simp only [Function.comp_apply, Fin.snoc_last]; rw [hval]; dsimp only [f]
    rw [Fin.snoc_last, Function.update_self]

private lemma integral_hoeffdingCondProj_snoc {r m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (hm : m + 1 ≤ r)
    {a : (Fin r → α) → ℝ} (ha_int : Integrable a (Measure.pi fun _ : Fin r ↦ μ)) :
    ∀ᵐ x : Fin m → α ∂(Measure.pi fun _ : Fin m ↦ μ),
      ∫ u, hoeffdingCondProj μ a (m + 1) (Fin.snoc x u) ∂μ = hoeffdingCondProj μ a m x := by
  have hm' : m ≤ r := by omega
  let e_tail : Fin 1 ⊕ Fin (r - (m + 1)) ≃ Fin (r - m) :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega : 1 + (r - (m + 1)) = r - m)).toEquiv
  let φ_tail : α × (Fin (r - (m + 1)) → α) ≃ᵐ (Fin (r - m) → α) :=
    ((MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ α)).symm.prodCongr
      (MeasurableEquiv.refl _)).trans
      (((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ Fin (r - (m + 1)) ↦ α)).symm).trans
        (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e_tail))
  have hmp_tail : MeasurePreserving φ_tail (μ.prod (Measure.pi fun _ : Fin (r - (m + 1)) ↦ μ))
      (Measure.pi fun _ : Fin (r - m) ↦ μ) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (r - m) ↦ μ) e_tail).comp
      ((measurePreserving_sumPiEquivProdPi_symm _).comp
        (((measurePreserving_piUnique (fun _ : Fin 1 ↦ μ)).symm).prod (MeasurePreserving.id _)))
  have hsplice_eq (x : Fin m → α) (u : α) (v : Fin (r - (m + 1)) → α) :
      spliceFin hm (Fin.snoc x u) v = spliceFin hm' x (φ_tail (u, v)) := by
    ext k; simp only [spliceFin]
    by_cases hkm : (k : ℕ) < m
    · have hkm1 : (k : ℕ) < m + 1 := by omega
      simp only [hkm1, hkm, ↓reduceDIte]
      rw [show (⟨k, hkm1⟩ : Fin (m + 1)) = Fin.castSucc ⟨k, hkm⟩ from rfl,
        Fin.snoc_castSucc (α := fun _ ↦ α)]
    · by_cases hkme : (k : ℕ) = m
      · have hkm1 : (k : ℕ) < m + 1 := by omega
        have hk0 : (⟨(k : ℕ) - m, by omega⟩ : Fin (r - m)) = e_tail (Sum.inl 0) := by
          ext; simp [e_tail, hkme]
        have hφ : φ_tail (u, v) (e_tail (Sum.inl 0)) = u := by
          simp only [φ_tail, MeasurableEquiv.trans_apply,
            MeasurableEquiv.piCongrLeft_apply_apply]; rfl
        simp only [hkm1, hkm, ↓reduceDIte]
        rw [show (⟨k, hkm1⟩ : Fin (m + 1)) = Fin.last m from Fin.ext hkme,
          Fin.snoc_last (α := fun _ ↦ α), hk0, hφ]
      · have hkm1 : ¬ ((k : ℕ) < m + 1) := by omega
        have hkidx : (⟨(k : ℕ) - m, by omega⟩ : Fin (r - m)) =
            e_tail (Sum.inr ⟨(k : ℕ) - (m + 1), by omega⟩) := by ext; simp [e_tail]; omega
        have hφ : φ_tail (u, v) (e_tail (Sum.inr ⟨(k : ℕ) - (m + 1), by omega⟩)) =
            v ⟨(k : ℕ) - (m + 1), by omega⟩ := by
          simp only [φ_tail, MeasurableEquiv.trans_apply,
            MeasurableEquiv.piCongrLeft_apply_apply]; rfl
        simp only [hkm1, hkm, ↓reduceDIte]; rw [hkidx, hφ]
  have hmp_full := (measurePreserving_spliceFinMeasEquiv μ hm').comp
    ((MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ μ)).prod hmp_tail)
  have hint_prod_full : Integrable
      (fun p : (Fin m → α) × (Fin (r - m) → α) ↦ a (spliceFin hm' p.1 p.2))
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin (r - m) ↦ μ)) := by
    simp_rw [← spliceFinMeasEquiv_apply hm']
    exact (measurePreserving_spliceFinMeasEquiv μ hm').integrable_comp_of_integrable ha_int
  have hint_prod : Integrable
      (fun q : (Fin m → α) × (α × (Fin (r - (m + 1)) → α)) ↦ a (spliceFin hm' q.1 (φ_tail q.2)))
      ((Measure.pi fun _ : Fin m ↦ μ).prod
        (μ.prod (Measure.pi fun _ : Fin (r - (m + 1)) ↦ μ))) := by
    rw [show (fun q : (Fin m → α) × (α × (Fin (r - (m + 1)) → α)) ↦
        a (spliceFin hm' q.1 (φ_tail q.2))) =
        fun q ↦ a (spliceFinMeasEquiv hm' (q.1, φ_tail q.2)) from
      funext fun q ↦ by rw [spliceFinMeasEquiv_apply hm']]
    exact hmp_full.integrable_comp_of_integrable ha_int
  filter_upwards [hint_prod.prod_right_ae, hint_prod_full.prod_right_ae] with x hx hx_full
  simp_rw [show ∀ u, hoeffdingCondProj μ a (m + 1) (Fin.snoc x u) =
      ∫ v, a (spliceFin hm' x (φ_tail (u, v))) ∂(Measure.pi fun _ : Fin (r - (m + 1)) ↦ μ) from
    fun u ↦ by rw [hoeffdingCondProj_eq_spliceFin μ a hm]
               exact integral_congr_ae (.of_forall fun v ↦ congrArg a (hsplice_eq x u v))]
  rw [← integral_prod _ hx]
  exact (integral_comp_mp hmp_tail hx_full.aestronglyMeasurable).trans
    (hoeffdingCondProj_eq_spliceFin μ a hm' x).symm

/-- Every Hoeffding component `hoeffdingComp μ a j` ($j \le r$) of an integrable symmetric kernel
$a$ is canonical (completely degenerate). -/
theorem isCanonicalKernel_hoeffdingComp {r j : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (hj : j ≤ r) {a : (Fin r → α) → ℝ}
    (ha_sym : IsSymmetricKernel a) (ha_int : Integrable a (Measure.pi fun _ : Fin r ↦ μ)) :
    IsCanonicalKernel μ (hoeffdingComp μ a j) := by
  cases j with
  | zero => exact isCanonicalKernel_zero μ _
  | succ n =>
    intro k
    have hpair (S : Finset (Fin (n + 1))) (hkS : k ∉ S) :
        ∀ᵐ y : Fin (n + 1) → α ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ),
          ∫ u, (hoeffdingCondProj μ a S.card ((Function.update y k u) ∘ S.orderEmbOfFin rfl)) ∂μ =
            hoeffdingCondProj μ a S.card (y ∘ S.orderEmbOfFin rfl) ∧
          ∫ u, (hoeffdingCondProj μ a (insert k S).card
              ((Function.update y k u) ∘ (insert k S).orderEmbOfFin rfl)) ∂μ =
            hoeffdingCondProj μ a S.card (y ∘ S.orderEmbOfFin rfl) := by
      have hsub : S.card + 1 ≤ r := by
        have hle := Finset.card_le_univ (insert k S)
        rw [Finset.card_insert_of_notMem hkS, Fintype.card_fin] at hle; omega
      have h1 (y : Fin (n + 1) → α) :
          ∫ u, hoeffdingCondProj μ a S.card ((Function.update y k u) ∘ S.orderEmbOfFin rfl) ∂μ =
            hoeffdingCondProj μ a S.card (y ∘ S.orderEmbOfFin rfl) := by
        have hcomp (u : α) : (Function.update y k u) ∘ S.orderEmbOfFin rfl =
            y ∘ S.orderEmbOfFin rfl := funext fun i ↦ by
          have hne : S.orderEmbOfFin rfl i ≠ k := fun h ↦
            hkS (h ▸ Finset.orderEmbOfFin_mem S rfl i)
          simp [Function.update_of_ne hne]
        simp_rw [hcomp, integral_const, probReal_univ, one_smul]
      have h2 : ∀ᵐ y : Fin (n + 1) → α ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ),
          ∫ u, hoeffdingCondProj μ a (insert k S).card
              ((Function.update y k u) ∘ (insert k S).orderEmbOfFin rfl) ∂μ =
            hoeffdingCondProj μ a S.card (y ∘ S.orderEmbOfFin rfl) := by
        filter_upwards [(TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (n + 1) ↦ μ)
          (S.orderEmbOfFin rfl).toEmbedding).quasiMeasurePreserving.ae
            (integral_hoeffdingCondProj_snoc μ hsub ha_int)] with y hy
        have hT : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem hkS
        have h_int (u : α) :
            hoeffdingCondProj μ a (insert k S).card
                ((Function.update y k u) ∘ (insert k S).orderEmbOfFin rfl) =
              hoeffdingCondProj μ a (S.card + 1) (Fin.snoc (y ∘ S.orderEmbOfFin rfl) u) := by
          obtain ⟨σ, hσ⟩ := insert_orderEmb_eq_snoc_comp k hkS y u
          rw [← hσ, (ha_sym.hoeffdingCondProj μ (S.card + 1)) σ]
          exact hoeffdingCondProj_congr_fin μ a hT fun i ↦ by
            have hu : (insert k S).orderEmbOfFin hT =
                ((Fin.castOrderIso hT.symm).toOrderEmbedding.trans
                  ((insert k S).orderEmbOfFin rfl)) :=
              (Finset.orderEmbOfFin_unique' hT fun v ↦
                Finset.orderEmbOfFin_mem (insert k S) rfl _).symm
            have := DFunLike.congr_fun hu (Fin.cast hT i)
            exact congrArg (Function.update y k u) (by simp at this; simp)
        rw [integral_congr_ae (.of_forall h_int)]; exact hy
      filter_upwards [h2] with y hy2; exact ⟨h1 y, hy2⟩
    have hae : ∀ᵐ y : Fin (n + 1) → α ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ),
        ∀ S ∈ ((Finset.univ : Finset (Fin (n + 1))).erase k).powerset,
          ∫ u, (hoeffdingCondProj μ a S.card ((Function.update y k u) ∘ S.orderEmbOfFin rfl)) ∂μ =
            hoeffdingCondProj μ a S.card (y ∘ S.orderEmbOfFin rfl) ∧
          ∫ u, (hoeffdingCondProj μ a (insert k S).card
              ((Function.update y k u) ∘ (insert k S).orderEmbOfFin rfl)) ∂μ =
            hoeffdingCondProj μ a S.card (y ∘ S.orderEmbOfFin rfl) :=
      (ae_ball_iff (Set.to_countable _)).mpr fun S hS ↦
        hpair S (fun hk ↦ (Finset.mem_erase.mp ((Finset.mem_powerset.mp hS) hk)).1 rfl)
    have hint_ae : ∀ᵐ y : Fin (n + 1) → α ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ),
        ∀ S : Finset (Fin (n + 1)), Integrable (fun u ↦ hoeffdingCondProj μ a S.card
          ((Function.update y k u) ∘ S.orderEmbOfFin rfl)) μ := ae_all_iff.mpr fun S ↦
      (((TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (n + 1) ↦ μ)
        (S.orderEmbOfFin rfl).toEmbedding).comp
          (TauCeti.measurePreserving_update_prod_pi
            (fun _ : Fin (n + 1) ↦ μ) k)).integrable_comp_of_integrable
            (Integrable.hoeffdingCondProj μ ha_int S.card)).prod_right_ae
    filter_upwards [hae, hint_ae] with y hy hy_int
    let F (S : Finset (Fin (n + 1))) : ℝ := ∫ u, (-1 : ℝ) ^ (n + 1 - S.card) *
      hoeffdingCondProj μ a S.card ((Function.update y k u) ∘ S.orderEmbOfFin rfl) ∂μ
    rw [show ∫ u, hoeffdingComp μ a (n + 1) (Function.update y k u) ∂μ = ∑ S, F S by
      simp_rw [hoeffdingComp_def]
      exact integral_finsetSum Finset.univ fun S _ ↦ (hy_int S).const_mul _]
    let Φ : ((Finset.univ : Finset (Fin (n + 1))).erase k).powerset × Bool ≃ Finset (Fin (n + 1)) :=
      ⟨fun p ↦ if p.2 then insert k p.1.1 else p.1.1,
       fun S ↦ (⟨S.erase k, Finset.mem_powerset.mpr (Finset.erase_subset_erase k
         (Finset.subset_univ _))⟩, decide (k ∈ S)),
       fun ⟨⟨S, hS⟩, b⟩ ↦ by
         have hkS : k ∉ S := fun hk ↦ (Finset.mem_erase.mp ((Finset.mem_powerset.mp hS) hk)).1 rfl
         cases b <;> simp [Finset.erase_insert hkS, hkS],
       fun S ↦ by by_cases hk : k ∈ S <;> simp [hk]⟩
    rw [← Fintype.sum_equiv Φ (fun p ↦ F (Φ p)) F (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun ⟨S, hS⟩ _ ↦ ?_
    have hkS : k ∉ S := fun hk ↦ (Finset.mem_erase.mp ((Finset.mem_powerset.mp hS) hk)).1 rfl
    have hST := hy S hS
    have hcard_le : S.card + 1 ≤ n + 1 := by
      have := Finset.card_le_univ (insert k S)
      rwa [Finset.card_insert_of_notMem hkS, Fintype.card_fin] at this
    have hF_ins : F (insert k S) = (-1 : ℝ) ^ (n + 1 - (S.card + 1)) *
        hoeffdingCondProj μ a S.card (y ∘ S.orderEmbOfFin rfl) := by
      change ∫ u, (-1 : ℝ) ^ (n + 1 - (insert k S).card) * hoeffdingCondProj μ a (insert k S).card
        ((Function.update y k u) ∘ (insert k S).orderEmbOfFin rfl) ∂μ = _
      rw [integral_const_mul, hST.2, Finset.card_insert_of_notMem hkS]
    have hF_S : F S = (-1 : ℝ) ^ (n + 1 - S.card) *
        hoeffdingCondProj μ a S.card (y ∘ S.orderEmbOfFin rfl) := by
      change ∫ u, (-1 : ℝ) ^ (n + 1 - S.card) * hoeffdingCondProj μ a S.card
        ((Function.update y k u) ∘ S.orderEmbOfFin rfl) ∂μ = _
      rw [integral_const_mul, hST.1]
    rw [Fintype.sum_bool]; change F (insert k S) + F S = 0; rw [hF_ins, hF_S]
    rw [← add_mul, show n + 1 - S.card = (n + 1 - (S.card + 1)) + 1 by omega, pow_succ]
    ring

end RegularityAndCanonicality

/-! ### 4. Cross-Subset $L^2$-Orthogonality on i.i.d. Paired Samples -/

section CrossSubsetOrthogonality

private lemma measurePreserving_emb_fst {n : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ν : Measure (α × β)) [IsProbabilityMeasure ν] (S : Finset (Fin n)) :
    MeasurePreserving (fun z : Fin n → α × β ↦ fun k ↦ (z (S.orderEmbOfFin rfl k)).1)
      (Measure.pi fun _ : Fin n ↦ ν) (Measure.pi fun _ : Fin S.card ↦ ν.fst) :=
  (measurePreserving_pi (fun _ : Fin S.card ↦ ν) (fun _ : Fin S.card ↦ ν.fst)
    (f := fun _ (x : α × β) ↦ x.1) (fun _ ↦ ⟨measurable_fst, rfl⟩)).comp
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ ν)
      (S.orderEmbOfFin rfl).toEmbedding)

private lemma measurePreserving_emb_snd {n : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ν : Measure (α × β)) [IsProbabilityMeasure ν] (T : Finset (Fin n)) :
    MeasurePreserving (fun z : Fin n → α × β ↦ fun k ↦ (z (T.orderEmbOfFin rfl k)).2)
      (Measure.pi fun _ : Fin n ↦ ν) (Measure.pi fun _ : Fin T.card ↦ ν.snd) :=
  (measurePreserving_pi (fun _ : Fin T.card ↦ ν) (fun _ : Fin T.card ↦ ν.snd)
    (f := fun _ (x : α × β) ↦ x.2) (fun _ ↦ ⟨measurable_snd, rfl⟩)).comp
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ ν)
      (T.orderEmbOfFin rfl).toEmbedding)

private lemma integral_mul_canonical_pi_eq_zero_left {n : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ν : Measure (α × β)) [IsProbabilityMeasure ν]
    {S T : Finset (Fin n)} {i : Fin n} (hiS : i ∈ S) (hiT : i ∉ T)
    {f : (Fin S.card → α) → ℝ} (hf_mem : MemLp f 2 (Measure.pi fun _ : Fin S.card ↦ ν.fst))
    (hf_can : IsCanonicalKernel ν.fst f)
    {g : (Fin T.card → β) → ℝ} (hg_mem : MemLp g 2 (Measure.pi fun _ : Fin T.card ↦ ν.snd)) :
    ∫ z : Fin n → α × β,
      f (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) * g (fun k ↦ (z (T.orderEmbOfFin rfl k)).2)
        ∂(Measure.pi fun _ : Fin n ↦ ν) = 0 := by
  have hS_range : i ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hiS
  obtain ⟨k₀, hk₀⟩ := hS_range
  let Pn : Measure (Fin n → α × β) := Measure.pi fun _ : Fin n ↦ ν
  have hmp_fst : MeasurePreserving (Prod.fst : α × β → α) ν ν.fst := ⟨measurable_fst, rfl⟩
  have hmp_S_fst := measurePreserving_emb_fst ν S
  have hfg_int : Integrable (fun z : Fin n → α × β ↦
      f (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) * g (fun k ↦ (z (T.orderEmbOfFin rfl k)).2)) Pn :=
    (hf_mem.comp_measurePreserving hmp_S_fst).integrable_mul
      (hg_mem.comp_measurePreserving (measurePreserving_emb_snd ν T))
  have hmp_upd := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin n ↦ ν) i
  have hprod_eq : (∫ z, f (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) *
      g (fun k ↦ (z (T.orderEmbOfFin rfl k)).2) ∂Pn) =
      ∫ z, (∫ u : α × β, f (fun k ↦ ((Function.update z i u) (S.orderEmbOfFin rfl k)).1) *
        g (fun k ↦ (z (T.orderEmbOfFin rfl k)).2) ∂ν) ∂Pn := by
    let F : (Fin n → α × β) → ℝ := fun z ↦
      f (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) * g (fun k ↦ (z (T.orderEmbOfFin rfl k)).2)
    have hcomp : (∫ q, F (Function.update q.1 i q.2)
        ∂((Measure.pi fun _ : Fin n ↦ ν).prod ν)) = ∫ z, F z ∂Pn :=
      integral_comp_mp hmp_upd hfg_int.aestronglyMeasurable
    have hF_int : Integrable (fun q : (Fin n → α × β) × (α × β) ↦
        F (Function.update q.1 i q.2)) ((Measure.pi fun _ : Fin n ↦ ν).prod ν) :=
      hmp_upd.integrable_comp_of_integrable hfg_int
    change ∫ z, F z ∂Pn = _
    rw [← hcomp, integral_prod _ hF_int]
    refine integral_congr_ae (.of_forall fun z ↦ integral_congr_ae (.of_forall fun u ↦ ?_))
    dsimp only [F]; congr 2; ext k
    have hne : T.orderEmbOfFin rfl k ≠ i := fun h ↦ hiT (h ▸ Finset.orderEmbOfFin_mem T rfl k)
    rw [Function.update_of_ne hne]
  rw [hprod_eq]; refine integral_eq_zero_of_ae ?_
  have hf_int_ae : ∀ᵐ x ∂(Measure.pi fun _ : Fin S.card ↦ ν.fst),
      Integrable (fun u : α ↦ f (Function.update x k₀ u)) ν.fst :=
    ((TauCeti.measurePreserving_update_prod_pi (fun _ : Fin S.card ↦ ν.fst)
      k₀).integrable_comp_of_integrable (hf_mem.integrable one_le_two)).prod_right_ae
  filter_upwards [(hmp_S_fst.quasiMeasurePreserving.ae (hf_can k₀)).and
    (hmp_S_fst.quasiMeasurePreserving.ae hf_int_ae)] with z ⟨hz, hz_int⟩
  have hf_upd (u : α × β) :
      (fun k ↦ ((Function.update z i u) (S.orderEmbOfFin rfl k)).1) =
        Function.update (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) k₀ u.1 := by
    ext k; by_cases hk : k = k₀
    · subst hk; simp [hk₀]
    · simp [Function.update_of_ne hk, Function.update_of_ne
        (fun h ↦ hk ((S.orderEmbOfFin rfl).injective (h.trans hk₀.symm)))]
  simp_rw [hf_upd, integral_mul_const]
  change (∫ u : α × β, f (Function.update (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) k₀ u.1) ∂ν) *
    g (fun k ↦ (z (T.orderEmbOfFin rfl k)).2) = 0
  rw [integral_comp_mp hmp_fst hz_int.aestronglyMeasurable, hz, zero_mul]

/-- Cross-subset $L^2$-orthogonality under $\nu^{\otimes n}$: if $S \ne T$ in $\mathrm{Fin}\,n$
and $f, g$ are canonical $L^2$ kernels under the marginals $\nu_{\mathrm{fst}}$ and
$\nu_{\mathrm{snd}}$, then $f((Z|_S)_1)$ and $g((Z|_T)_2)$ are $L^2$-orthogonal. -/
theorem integral_mul_canonical_pi_eq_zero_of_ne {n : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ν : Measure (α × β)) [IsProbabilityMeasure ν]
    {S T : Finset (Fin n)} (hST : S ≠ T)
    {f : (Fin S.card → α) → ℝ} (hf_mem : MemLp f 2 (Measure.pi fun _ : Fin S.card ↦ ν.fst))
    (hf_can : IsCanonicalKernel ν.fst f)
    {g : (Fin T.card → β) → ℝ} (hg_mem : MemLp g 2 (Measure.pi fun _ : Fin T.card ↦ ν.snd))
    (hg_can : IsCanonicalKernel ν.snd g) :
    ∫ z : Fin n → α × β,
      f (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) * g (fun k ↦ (z (T.orderEmbOfFin rfl k)).2)
        ∂(Measure.pi fun _ : Fin n ↦ ν) = 0 := by
  have hne : (∃ i ∈ S, i ∉ T) ∨ (∃ i ∈ T, i ∉ S) := by
    by_contra h; push Not at h; exact hST (Finset.Subset.antisymm h.1 h.2)
  rcases hne with ⟨i, hiS, hiT⟩ | ⟨i, hiT, hiS⟩
  · exact integral_mul_canonical_pi_eq_zero_left ν hiS hiT hf_mem hf_can hg_mem
  · let ν' : Measure (β × α) := ν.map Prod.swap
    have hmp_swap : MeasurePreserving (fun z : Fin n → α × β ↦ fun k ↦ (z k).swap)
        (Measure.pi fun _ : Fin n ↦ ν) (Measure.pi fun _ : Fin n ↦ ν') :=
      measurePreserving_pi (fun _ : Fin n ↦ ν) (fun _ : Fin n ↦ ν')
        (f := fun _ (x : α × β) ↦ x.swap) (fun _ ↦ ⟨measurable_swap, rfl⟩)
    have hfst : ν'.fst = ν.snd := Measure.fst_map_swap
    have hsnd : ν'.snd = ν.fst := Measure.snd_map_swap
    have hint : AEStronglyMeasurable (fun w : Fin n → β × α ↦
        g (fun k ↦ (w (T.orderEmbOfFin rfl k)).1) * f (fun k ↦ (w (S.orderEmbOfFin rfl k)).2))
        (Measure.pi fun _ : Fin n ↦ ν') :=
      ((hg_mem.comp_measurePreserving (hfst ▸ measurePreserving_emb_fst ν' T)).integrable_mul
        (hf_mem.comp_measurePreserving
          (hsnd ▸ measurePreserving_emb_snd ν' S))).aestronglyMeasurable
    rw [show (fun z : Fin n → α × β ↦
        f (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) * g (fun k ↦ (z (T.orderEmbOfFin rfl k)).2)) =
        fun z ↦ (fun w : Fin n → β × α ↦ g (fun k ↦ (w (T.orderEmbOfFin rfl k)).1) *
          f (fun k ↦ (w (S.orderEmbOfFin rfl k)).2)) (fun k ↦ (z k).swap) from
      funext fun z ↦ by simp [mul_comm], integral_comp_mp hmp_swap hint]
    exact integral_mul_canonical_pi_eq_zero_left ν' hiT hiS (hfst ▸ hg_mem) (hfst ▸ hg_can)
      (hsnd ▸ hf_mem)

/-- Cross-subset $L^2$-orthogonality on i.i.d. paired random variables $(X_i, Y_i)$: for
$S \ne T$, if $f, g$ are canonical $L^2$ kernels under the marginals $\nu_{\mathrm{fst}},
\nu_{\mathrm{snd}}$, then $\mathbb{E}[f(X|_S) g(Y|_T)] = 0$. -/
theorem integral_mul_canonical_eq_zero_of_ne {n : ℕ} {α β Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → α} {Y : Fin n → Ω → β} (ν : Measure (α × β))
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_ident : ∀ i, Measure.map (fun ω ↦ (X i ω, Y i ω)) P = ν)
    {S T : Finset (Fin n)} (hST : S ≠ T)
    {f : (Fin S.card → α) → ℝ} (hf_mem : MemLp f 2 (Measure.pi fun _ : Fin S.card ↦ ν.fst))
    (hf_can : IsCanonicalKernel ν.fst f)
    {g : (Fin T.card → β) → ℝ} (hg_mem : MemLp g 2 (Measure.pi fun _ : Fin T.card ↦ ν.snd))
    (hg_can : IsCanonicalKernel ν.snd g) :
    ∫ ω, f (fun k ↦ X (S.orderEmbOfFin rfl k) ω) *
        g (fun k ↦ Y (T.orderEmbOfFin rfl k) ω) ∂P = 0 := by
  have hlaw_i (i : Fin n) : HasLaw (fun ω ↦ (X i ω, Y i ω)) ν P :=
    ⟨((hX_meas i).prodMk (hY_meas i)).aemeasurable, hXY_ident i⟩
  have hne_n : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact hST (Subsingleton.elim S T)
  have hν_prob : IsProbabilityMeasure ν :=
    (hlaw_i ⟨0, hne_n⟩).isProbabilityMeasure_iff.mp inferInstance
  have hmeas_fg : AEStronglyMeasurable (fun z : Fin n → α × β ↦
      f (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) * g (fun k ↦ (z (T.orderEmbOfFin rfl k)).2))
      (Measure.pi fun _ : Fin n ↦ ν) :=
    ((hf_mem.comp_measurePreserving (measurePreserving_emb_fst ν S)).integrable_mul
      (hg_mem.comp_measurePreserving (measurePreserving_emb_snd ν T))).aestronglyMeasurable
  rw [show (fun ω ↦ f (fun k ↦ X (S.orderEmbOfFin rfl k) ω) *
        g (fun k ↦ Y (T.orderEmbOfFin rfl k) ω)) =
      (fun z : Fin n → α × β ↦ f (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) *
        g (fun k ↦ (z (T.orderEmbOfFin rfl k)).2)) ∘ (fun ω i ↦ (X i ω, Y i ω)) from rfl,
    (hXY_indep.hasLaw_pi hlaw_i).integral_comp hmeas_fg]
  exact integral_mul_canonical_pi_eq_zero_of_ne ν hST hf_mem hf_can hg_mem hg_can

end CrossSubsetOrthogonality

/-! ### 5. Hoeffding Variance Components and Exact Finite-Sample $U$-Statistic Variance Formula -/

section VarianceFormula

/-- The $j$-th Hoeffding variance component
$\sigma_{j}^2 = \int a_j(x)^2\,\mathrm{d}\mu^{\otimes j}$ of a kernel $h$. -/
noncomputable def hoeffdingVarComp {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : (Fin r → α) → ℝ) (j : ℕ) : ℝ :=
  ∫ x, (hoeffdingComp μ h j x) ^ 2 ∂(Measure.pi fun _ : Fin j ↦ μ)

/-- Defining formula for `ProbabilityTheory.hoeffdingVarComp`. -/
theorem hoeffdingVarComp_def {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : (Fin r → α) → ℝ) (j : ℕ) :
    hoeffdingVarComp μ h j = ∫ x, (hoeffdingComp μ h j x) ^ 2 ∂(Measure.pi fun _ : Fin j ↦ μ) :=
  by delta hoeffdingVarComp; rfl

/-- Every Hoeffding variance component is nonnegative. -/
theorem hoeffdingVarComp_nonneg {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : (Fin r → α) → ℝ) (j : ℕ) : 0 ≤ hoeffdingVarComp μ h j :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- At $j = 0$, `hoeffdingVarComp μ h 0 = (∫ h dμ^r)^2`. -/
@[simp]
theorem hoeffdingVarComp_zero {r : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : (Fin r → α) → ℝ) :
    hoeffdingVarComp μ h 0 = (∫ y, h y ∂(Measure.pi fun _ : Fin r ↦ μ)) ^ 2 := by
  simp [hoeffdingVarComp_def, integral_const, Measure.real, Measure.pi_empty_univ]

private lemma variance_hoeffdingComp_eq {r j : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (hj1 : 1 ≤ j) (hj : j ≤ r) {h : (Fin r → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) (hh2 : MemLp h 2 (Measure.pi fun _ : Fin r ↦ μ)) :
    Var[hoeffdingComp μ h j; Measure.pi fun _ : Fin j ↦ μ] = hoeffdingVarComp μ h j := by
  have hm := MemLp.hoeffdingComp μ hh2 j
  have hmean : ∫ x, hoeffdingComp μ h j x ∂(Measure.pi fun _ : Fin j ↦ μ) = 0 :=
    (isCanonicalKernel_hoeffdingComp μ hj hh_sym (hh2.integrable one_le_two)).integral_eq_zero
      μ hj1 (Integrable.hoeffdingComp μ (hh2.integrable one_le_two) j)
  rw [variance_eq_integral hm.aemeasurable, hmean]
  simp [hoeffdingVarComp_def]

private def orderEmbEquivPowersetCard (r n : ℕ) :
    (Fin r ↪o Fin n) ≃ (Finset.univ : Finset (Fin n)).powersetCard r where
  toFun e := ⟨Finset.univ.image e, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ,
      Fintype.card_fin]⟩⟩
  invFun I := I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2
  left_inv e := (Finset.orderEmbOfFin_unique' (by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin])
      fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)).symm
  right_inv I := Subtype.ext <| by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.range_orderEmbOfFin]

private lemma empiricalUStat_eq_sum_hoeffdingComp {r n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : (Fin r → α) → ℝ) (hrn : r ≤ n) (x : Fin n → α) :
    empiricalUStat r h x =
      ∫ y, h y ∂(Measure.pi fun _ : Fin r ↦ μ) +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ 1 ≤ S.card ∧ S.card ≤ r),
          (((n - S.card).choose (r - S.card) : ℝ) / (n.choose r : ℝ)) *
            hoeffdingComp μ h S.card (x ∘ S.orderEmbOfFin rfl) := by
  let 𝒫ᵣ := (Finset.univ : Finset (Fin n)).powersetCard r
  let ℱ := Finset.univ.filter (fun S : Finset (Fin n) ↦ 1 ≤ S.card ∧ S.card ≤ r)
  let Z (S : Finset (Fin n)) : ℝ := hoeffdingComp μ h S.card (x ∘ S.orderEmbOfFin rfl)
  have hsum_emb : ∑ e : Fin r ↪o Fin n, h (x ∘ e) =
      ∑ I ∈ 𝒫ᵣ, ∑ S ∈ I.powerset, Z S := by
    rw [← Finset.sum_coe_sort 𝒫ᵣ]
    refine Fintype.sum_equiv (orderEmbEquivPowersetCard r n)
      (fun e ↦ h (x ∘ e)) (fun I ↦ ∑ S ∈ I.1.powerset, Z S) fun e ↦ ?_
    have he := (orderEmbEquivPowersetCard r n).left_inv e
    have hI : ((orderEmbEquivPowersetCard r n) e).1.card = r :=
      (Finset.mem_powersetCard.mp ((orderEmbEquivPowersetCard r n) e).2).2
    have hord : ((orderEmbEquivPowersetCard r n) e).1.orderEmbOfFin hI = e := he
    calc h (x ∘ e)
        = h (x ∘ ((orderEmbEquivPowersetCard r n) e).1.orderEmbOfFin hI) := by rw [hord]
      _ = ∑ S ∈ ((orderEmbEquivPowersetCard r n) e).1.powerset, Z S :=
          (sum_powerset_hoeffdingComp_eq μ h hI x).symm
  have hswap : ∑ I ∈ 𝒫ᵣ, ∑ S ∈ I.powerset, Z S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ r),
        ((𝒫ᵣ.filter (S ⊆ ·)).card : ℝ) * Z S := by
    rw [Finset.sum_sigma' 𝒫ᵣ fun I ↦ I.powerset]
    have hbij : ∑ p ∈ 𝒫ᵣ.sigma (fun I ↦ I.powerset), Z p.2 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ r),
          ∑ _I ∈ 𝒫ᵣ.filter (S ⊆ ·), Z S := by
      rw [Finset.sum_sigma' (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ r)
        fun S ↦ 𝒫ᵣ.filter (S ⊆ ·)]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨I, S⟩ hp ↦ ?_)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) (fun ⟨S, I⟩ hSI ↦ ⟨⟨I, S⟩, ?_, rfl⟩)
        (fun _ _ ↦ rfl)
      · simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter,
          Finset.mem_univ] at hp ⊢
        have hIc : I.card = r := (Finset.mem_powersetCard.mp hp.1).2
        exact ⟨⟨trivial, (Finset.card_le_card hp.2).trans_eq hIc⟩, hp.1, hp.2⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_powerset] at hSI ⊢
        exact ⟨hSI.2.1, hSI.2.2⟩
    rw [hbij]; refine Finset.sum_congr rfl fun S _ ↦ ?_; simp [Finset.sum_const]
  have hcount : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ r),
      (𝒫ᵣ.filter (S ⊆ ·)).card = (n - S.card).choose (r - S.card) := fun S hS ↦ by
    simpa [𝒫ᵣ, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_powersetCard_subset S Finset.univ r (Finset.subset_univ S)
        (Finset.mem_filter.mp hS).2
  have hsplit : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ r),
        (((n - S.card).choose (r - S.card) : ℝ) * Z S) =
      (n.choose r : ℝ) * (∫ y, h y ∂(Measure.pi fun _ : Fin r ↦ μ)) +
        ∑ S ∈ ℱ, (((n - S.card).choose (r - S.card) : ℝ) * Z S) := by
    have hmem0 :
        (∅ : Finset (Fin n)) ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    rw [← Finset.add_sum_erase _ _ hmem0]
    have hZ0 : Z ∅ = ∫ y, h y ∂(Measure.pi fun _ : Fin r ↦ μ) := by
      dsimp only [Z]
      rw [hoeffdingComp_congr_fin μ h Finset.card_empty
          (fun i ↦ Fin.elim0 (Fin.cast Finset.card_empty i)),
        hoeffdingComp_zero (x := (Fin.elim0 : Fin 0 → α))]
    rw [Finset.card_empty, Nat.sub_zero, Nat.sub_zero, hZ0]; congr 1
    refine Finset.sum_congr (Finset.ext fun S ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ℱ]
    exact ⟨fun ⟨hne, hle⟩ ↦ ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), hle⟩,
      fun ⟨hpos, hle⟩ ↦ ⟨(Finset.card_pos.mp hpos).ne_empty, hle⟩⟩
  have hnr_ne : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrn).ne'
  rw [empiricalUStat_def, hsum_emb, hswap]
  rw [show ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ r),
      ((𝒫ᵣ.filter (S ⊆ ·)).card : ℝ) * Z S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ r),
        ((n - S.card).choose (r - S.card) : ℝ) * Z S from
    Finset.sum_congr rfl fun S hS ↦ by rw [hcount S hS]]
  rw [hsplit, mul_add, ← mul_assoc, inv_mul_cancel₀ hnr_ne, one_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [div_eq_inv_mul, mul_assoc]

/-- **Hoeffding's exact finite-sample $U$-statistic variance formula** on $\mu^{\otimes n}$
(Hoeffding 1948, Theorem 5.2; Serfling 1980, §5.2.1): for a symmetric kernel $h \in
L^2(\mu^{\otimes r})$ ($r \le n$),
$\mathrm{Var}_{\mu^{\otimes n}}(U_{n, r}(h)) =
\sum_{j = 1}^r \frac{\binom{r}{j}^2}{\binom{n}{j}} \sigma_j^2$. -/
theorem variance_empiricalUStat_pi_eq_sum_hoeffdingVarComp {r n : ℕ} {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (hrn : r ≤ n)
    {h : (Fin r → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin r ↦ μ)) :
    Var[fun x : Fin n → α ↦ empiricalUStat r h x; Measure.pi fun _ : Fin n ↦ μ] =
      ∑ j ∈ Finset.Icc 1 r,
        ((r.choose j : ℝ) ^ 2 / (n.choose j : ℝ)) * hoeffdingVarComp μ h j := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let ℱ := Finset.univ.filter (fun S : Finset (Fin n) ↦ 1 ≤ S.card ∧ S.card ≤ r)
  let c (j : ℕ) : ℝ := ((n - j).choose (r - j) : ℝ) / (n.choose r : ℝ)
  let Z (S : Finset (Fin n)) (x : Fin n → α) : ℝ :=
    hoeffdingComp μ h S.card (x ∘ S.orderEmbOfFin rfl)
  let Y (S : Finset (Fin n)) (x : Fin n → α) : ℝ := c S.card * Z S x
  have hmp_S (S : Finset (Fin n)) :
      MeasurePreserving (fun x : Fin n → α ↦ x ∘ S.orderEmbOfFin rfl) Pn
        (Measure.pi fun _ : Fin S.card ↦ μ) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ)
      (S.orderEmbOfFin rfl).toEmbedding
  have hZ_mem (S : Finset (Fin n)) : MemLp (Z S) 2 Pn :=
    (MemLp.hoeffdingComp μ hh2 S.card).comp_measurePreserving (hmp_S S)
  have hY_mem (S : Finset (Fin n)) (_ : S ∈ ℱ) : MemLp (Y S) 2 Pn := (hZ_mem S).const_mul _
  have hsum_mem : MemLp (fun x ↦ ∑ S ∈ ℱ, Y S x) 2 Pn := memLp_finsetSum ℱ hY_mem
  have hU_eq : (fun x : Fin n → α ↦ empiricalUStat r h x) =
      fun x ↦ (∫ y, h y ∂(Measure.pi fun _ : Fin r ↦ μ)) + ∑ S ∈ ℱ, Y S x :=
    funext fun x ↦ empiricalUStat_eq_sum_hoeffdingComp μ h hrn x
  rw [hU_eq, variance_const_add hsum_mem.aestronglyMeasurable, variance_fun_sum' hY_mem]
  have hZ_mean (S : Finset (Fin n)) (hS : S ∈ ℱ) : ∫ x, Z S x ∂Pn = 0 := by
    have hS_bounds := (Finset.mem_filter.mp hS).2
    rw [integral_comp_mp (hmp_S S) (MemLp.hoeffdingComp μ hh2 S.card).aestronglyMeasurable]
    exact (isCanonicalKernel_hoeffdingComp μ hS_bounds.2 hh_sym
      (hh2.integrable one_le_two)).integral_eq_zero μ hS_bounds.1
        (Integrable.hoeffdingComp μ (hh2.integrable one_le_two) S.card)
  let ν : Measure (α × α) := μ.map (fun a ↦ (a, a))
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk measurable_id).aemeasurable).mpr
      inferInstance
  have hfst : ν.fst = μ := by
    rw [show ν = μ.map (fun a ↦ (id a, id a)) from rfl,
      Measure.fst_map_prodMk measurable_id measurable_id, Measure.map_id]
  have hsnd : ν.snd = μ := by
    rw [show ν = μ.map (fun a ↦ (id a, id a)) from rfl,
      Measure.snd_map_prodMk measurable_id measurable_id, Measure.map_id]
  have hmp_diag : MeasurePreserving (fun x : Fin n → α ↦ fun i ↦ (x i, x i)) Pn
      (Measure.pi fun _ : Fin n ↦ ν) :=
    measurePreserving_pi (fun _ : Fin n ↦ μ) (fun _ : Fin n ↦ ν)
      (f := fun _ a ↦ (a, a)) (fun _ ↦ ⟨measurable_id.prodMk measurable_id, rfl⟩)
  have hcov (S T : Finset (Fin n)) (hS : S ∈ ℱ) (hT : T ∈ ℱ) :
      cov[Y S, Y T; Pn] = if S = T then (c S.card) ^ 2 * hoeffdingVarComp μ h S.card else 0 := by
    have hS_bounds := (Finset.mem_filter.mp hS).2
    have hT_bounds := (Finset.mem_filter.mp hT).2
    by_cases hST : S = T
    · subst hST; simp only [ite_true]
      rw [covariance_self (hY_mem S hS).aemeasurable, variance_const_mul,
        show Z S = hoeffdingComp μ h S.card ∘ (fun x ↦ x ∘ S.orderEmbOfFin rfl) from rfl,
        ← variance_map ((hmp_S S).map_eq.symm ▸ (MemLp.hoeffdingComp μ hh2 S.card).aemeasurable)
          (hmp_S S).measurable.aemeasurable, (hmp_S S).map_eq,
        variance_hoeffdingComp_eq μ hS_bounds.1 hS_bounds.2 hh_sym hh2]
    · simp only [hST, ite_false]
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_eq_sub (hZ_mem S) (hZ_mem T), hZ_mean S hS, hZ_mean T hT, mul_zero, sub_zero]
      let fS : (Fin S.card → α) → ℝ := hoeffdingComp μ h S.card
      let gT : (Fin T.card → α) → ℝ := hoeffdingComp μ h T.card
      have hfS_mem : MemLp fS 2 (Measure.pi fun _ : Fin S.card ↦ ν.fst) :=
        hfst ▸ MemLp.hoeffdingComp μ hh2 S.card
      have hgT_mem : MemLp gT 2 (Measure.pi fun _ : Fin T.card ↦ ν.snd) :=
        hsnd ▸ MemLp.hoeffdingComp μ hh2 T.card
      have hprod_mem : AEStronglyMeasurable (fun z : Fin n → α × α ↦
          fS (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) *
            gT (fun k ↦ (z (T.orderEmbOfFin rfl k)).2)) (Measure.pi fun _ : Fin n ↦ ν) :=
        ((hfS_mem.comp_measurePreserving (measurePreserving_emb_fst ν S)).integrable_mul
          (hgT_mem.comp_measurePreserving (measurePreserving_emb_snd ν T))).aestronglyMeasurable
      have hprod_eq : Pn[Z S * Z T] = ∫ z : Fin n → α × α,
          fS (fun k ↦ (z (S.orderEmbOfFin rfl k)).1) *
            gT (fun k ↦ (z (T.orderEmbOfFin rfl k)).2) ∂(Measure.pi fun _ : Fin n ↦ ν) :=
        integral_comp_mp hmp_diag hprod_mem
      rw [hprod_eq, integral_mul_canonical_pi_eq_zero_of_ne ν hST hfS_mem
        (hfst ▸ isCanonicalKernel_hoeffdingComp μ hS_bounds.2 hh_sym (hh2.integrable one_le_two))
        hgT_mem (hsnd ▸ isCanonicalKernel_hoeffdingComp μ hT_bounds.2 hh_sym
          (hh2.integrable one_le_two)), mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun T hT ↦ hcov S T hS hT]
  rw [Finset.sum_congr rfl fun S hS ↦ by
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hS h]]
  have hℱ_eq : ℱ =
      (Finset.Icc 1 r).biUnion fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext S; simp [ℱ, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_Icc]
  rw [hℱ_eq, Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun S h1 h2 ↦
    hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_bounds := Finset.mem_Icc.mp hj
  have hsum_j : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (c S.card) ^ 2 * hoeffdingVarComp μ h S.card =
      ((n.choose j : ℝ)) * ((c j) ^ 2 * hoeffdingVarComp μ h j) := by
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum_j, ← mul_assoc]
  congr 1
  have hnr_ne : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrn).ne'
  have hnj_ne : (n.choose j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (hj_bounds.2.trans hrn)).ne'
  have hchoose : (n.choose j : ℝ) * ((n - j).choose (r - j) : ℝ) =
      (n.choose r : ℝ) * (r.choose j : ℝ) := by
    exact_mod_cast (Nat.choose_mul hj_bounds.2).symm
  dsimp only [c]
  calc (n.choose j : ℝ) * (((n - j).choose (r - j) : ℝ) / (n.choose r : ℝ)) ^ 2
      = (((n.choose j : ℝ) * ((n - j).choose (r - j) : ℝ)) ^ 2 / (n.choose j : ℝ)) /
          (n.choose r : ℝ) ^ 2 := by
        field_simp [hnr_ne, hnj_ne]
    _ = (((n.choose r : ℝ) * (r.choose j : ℝ)) ^ 2 / (n.choose j : ℝ)) /
          (n.choose r : ℝ) ^ 2 := by rw [hchoose]
    _ = (r.choose j : ℝ) ^ 2 / (n.choose j : ℝ) := by field_simp [hnr_ne, hnj_ne]

/-- **Hoeffding's exact finite-sample $U$-statistic variance formula** for `orderedUStatistic` on
$\mu^{\otimes n}$. -/
theorem variance_orderedUStatistic_pi_eq_sum_hoeffdingVarComp {r n : ℕ} {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (hrn : r ≤ n)
    {h : (Fin r → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin r ↦ μ)) :
    Var[fun x : Fin n → α ↦ orderedUStatistic h x; Measure.pi fun _ : Fin n ↦ μ] =
      ∑ j ∈ Finset.Icc 1 r,
        ((r.choose j : ℝ) ^ 2 / (n.choose j : ℝ)) * hoeffdingVarComp μ h j := by
  simp_rw [← empiricalUStat_eq_orderedUStatistic hh_sym]
  exact variance_empiricalUStat_pi_eq_sum_hoeffdingVarComp μ hrn hh_sym hh2

/-- **Hoeffding's exact finite-sample $U$-statistic variance formula** on i.i.d. observations
$X_0, \dots, X_{n - 1}$ with common distribution $\mu$. -/
theorem variance_empiricalUStat_eq_sum_hoeffdingVarComp {r n : ℕ} {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hr : 1 ≤ r) (hrn : r ≤ n) {X : Fin n → Ω → α} (μ : Measure α)
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, Measure.map (X i) P = μ) {h : (Fin r → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) (hh2 : MemLp h 2 (Measure.pi fun _ : Fin r ↦ μ)) :
    Var[fun ω ↦ empiricalUStat r h (fun i ↦ X i ω); P] =
      ∑ j ∈ Finset.Icc 1 r,
        ((r.choose j : ℝ) ^ 2 / (n.choose j : ℝ)) * hoeffdingVarComp μ h j := by
  have hlaw_i (i : Fin n) : HasLaw (X i) μ P := ⟨(hX_meas i).aemeasurable, hX_ident i⟩
  have hlaw_pi := hX_indep.hasLaw_pi hlaw_i
  have hμ_prob : IsProbabilityMeasure μ :=
    (hlaw_i ⟨0, lt_of_lt_of_le Nat.zero_lt_one (hr.trans hrn)⟩).isProbabilityMeasure_iff.mp
      inferInstance
  have hU_aem : AEMeasurable (empiricalUStat r h) (Measure.pi fun _ : Fin n ↦ μ) :=
    (memLp_empiricalUStat fun e ↦ hh2.comp_measurePreserving
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ)
        e.toEmbedding)).aestronglyMeasurable.aemeasurable
  change Var[(empiricalUStat r h) ∘ (fun ω i ↦ X i ω); P] = _
  rw [← variance_map (hlaw_pi.map_eq.symm ▸ hU_aem) hlaw_pi.aemeasurable, hlaw_pi.map_eq]
  exact variance_empiricalUStat_pi_eq_sum_hoeffdingVarComp μ hrn hh_sym hh2

private lemma integrable_pi_fin_one_rademacher :
    Integrable (fun u : Fin 1 → Bool ↦
      rademacherBool (MeasurableEquiv.funUnique (Fin 1) Bool u))
      (Measure.pi fun _ : Fin 1 ↦ fairBoolMeasure) :=
  (memLp_rademacherBool.comp_measurePreserving
    (measurePreserving_funUnique fairBoolMeasure (Fin 1))).integrable one_le_two

private lemma integral_pi_fin_one_rademacher :
    ∫ u : Fin 1 → Bool, rademacherBool (MeasurableEquiv.funUnique (Fin 1) Bool u)
      ∂(Measure.pi fun _ : Fin 1 ↦ fairBoolMeasure) = 0 :=
  (integral_comp_mp (measurePreserving_funUnique fairBoolMeasure (Fin 1))
    Measurable.of_discrete.aestronglyMeasurable).trans integral_rademacherBool

/-- Degenerate non-vacuity witness ($r = 2, n = 3$, Rademacher on `Bool`): $h(y) = y_0 y_1$ is
symmetric, square-integrable, and has $\sigma_1^2 = 0$, $\sigma_2^2 = 1 > 0$, and exact
$U$-statistic variance $1 / 3$. -/
theorem exists_hoeffdingDecomp_degenerate_witness :
    ∃ (μ : Measure Bool) (h : (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ IsSymmetricKernel h ∧
      MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ) ∧
      hoeffdingVarComp μ h 1 = 0 ∧ 0 < hoeffdingVarComp μ h 2 ∧
      Var[fun x : Fin 3 → Bool ↦ empiricalUStat 2 h x; Measure.pi fun _ : Fin 3 ↦ μ] =
        (1 / 3 : ℝ) := by
  let h : (Fin 2 → Bool) → ℝ := fun y ↦ rademacherBool (y 0) * rademacherBool (y 1)
  have hsym : IsSymmetricKernel h := fun σ y ↦ by
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases h2 (σ 0) with h0 | h0 <;> rcases h2 (σ 1) with h1 | h1 <;> simp_all [h, mul_comm]
  have hmem : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ fairBoolMeasure) :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun y ↦ by
      cases h0 : y 0 <;> cases h1 : y 1 <;> simp [h, h0, h1])
  have hmean : ∫ y, h y ∂(Measure.pi fun _ : Fin 2 ↦ fairBoolMeasure) = 0 :=
    (integral_comp_mp (measurePreserving_finTwoArrow fairBoolMeasure)
      (g := fun p : Bool × Bool ↦ rademacherBool p.1 * rademacherBool p.2)
      Measurable.of_discrete.aestronglyMeasurable).trans
      (by rw [integral_prod_mul, integral_rademacherBool, mul_zero])
  have hcomp1 (x : Fin 1 → Bool) : hoeffdingComp fairBoolMeasure h 1 x = 0 := by
    rw [hoeffdingComp_one, hoeffdingCondProj_one_eq_integral_finCons, hoeffdingCondProj_zero,
      hmean, sub_zero]
    simp_rw [show ∀ u : Fin 1 → Bool, h (Fin.cons (x 0) u) =
      rademacherBool (x 0) * rademacherBool (MeasurableEquiv.funUnique (Fin 1) Bool u) from
        fun u ↦ by simp [h, MeasurableEquiv.funUnique]]
    rw [integral_const_mul, integral_pi_fin_one_rademacher, mul_zero]
  have hvar1 : hoeffdingVarComp fairBoolMeasure h 1 = 0 := by simp [hoeffdingVarComp_def, hcomp1]
  have hcomp2 (x : Fin 2 → Bool) : hoeffdingComp fairBoolMeasure h 2 x = h x := by
    rw [hoeffdingComp_two_fin_two, hmean, add_zero]
    have hm1 (t : Bool) : ∫ u, h ![t, u] ∂fairBoolMeasure = 0 := by
      simp [h, integral_fairBoolMeasure]
    rw [hm1 (x 0), hm1 (x 1), sub_zero, sub_zero]
  have hvar2 : hoeffdingVarComp fairBoolMeasure h 2 = 1 := by
    rw [hoeffdingVarComp_def]; simp_rw [hcomp2]
    have hsq : ∀ y : Fin 2 → Bool, (h y) ^ 2 = 1 := fun y ↦ by
      cases h0 : y 0 <;> cases h1 : y 1 <;> simp [h, h0, h1]
    simp [hsq, probReal_univ]
  have hvarU : Var[fun x : Fin 3 → Bool ↦ empiricalUStat 2 h x;
      Measure.pi fun _ : Fin 3 ↦ fairBoolMeasure] = 1 / 3 := by
    rw [variance_empiricalUStat_pi_eq_sum_hoeffdingVarComp fairBoolMeasure (by decide) hsym hmem,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), hvar1, hvar2]; norm_num
  exact ⟨fairBoolMeasure, h, inferInstance, hsym, hmem, hvar1, by norm_num [hvar2], hvarU⟩

/-- Non-degenerate witness ($r = 2, n = 3$, Rademacher on `Bool`): $h(y) = y_0 + y_1$ is
symmetric, square-integrable, and has $\sigma_1^2 = 1 > 0$, $\sigma_2^2 = 0$, and exact
$U$-statistic variance $4 / 3$. -/
theorem exists_hoeffdingDecomp_nondegenerate_witness :
    ∃ (μ : Measure Bool) (h : (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure μ ∧ IsSymmetricKernel h ∧
      MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ) ∧
      0 < hoeffdingVarComp μ h 1 ∧ hoeffdingVarComp μ h 2 = 0 ∧
      Var[fun x : Fin 3 → Bool ↦ empiricalUStat 2 h x; Measure.pi fun _ : Fin 3 ↦ μ] =
        (4 / 3 : ℝ) := by
  let h : (Fin 2 → Bool) → ℝ := fun y ↦ rademacherBool (y 0) + rademacherBool (y 1)
  have hsym : IsSymmetricKernel h := fun σ y ↦ by
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases h2 (σ 0) with h0 | h0 <;> rcases h2 (σ 1) with h1 | h1 <;> simp_all [h, add_comm]
  have hmem : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ fairBoolMeasure) :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 2 (.of_forall fun y ↦ by
      cases h0 : y 0 <;> cases h1 : y 1 <;> norm_num [h, h0, h1])
  have hmean : ∫ y, h y ∂(Measure.pi fun _ : Fin 2 ↦ fairBoolMeasure) = 0 :=
    (integral_comp_mp (measurePreserving_finTwoArrow fairBoolMeasure)
      (g := fun p : Bool × Bool ↦ rademacherBool p.1 + rademacherBool p.2)
      Measurable.of_discrete.aestronglyMeasurable).trans (by
        rw [integral_add .of_finite .of_finite,
          integral_comp_mp measurePreserving_fst Measurable.of_discrete.aestronglyMeasurable,
          integral_comp_mp measurePreserving_snd Measurable.of_discrete.aestronglyMeasurable,
          integral_rademacherBool, add_zero])
  have hcomp1 (x : Fin 1 → Bool) : hoeffdingComp fairBoolMeasure h 1 x = rademacherBool (x 0) := by
    rw [hoeffdingComp_one, hoeffdingCondProj_one_eq_integral_finCons, hoeffdingCondProj_zero,
      hmean, sub_zero]
    simp_rw [show ∀ u : Fin 1 → Bool, h (Fin.cons (x 0) u) =
      rademacherBool (x 0) + rademacherBool (MeasurableEquiv.funUnique (Fin 1) Bool u) from
        fun u ↦ by simp [h, MeasurableEquiv.funUnique]]
    rw [integral_add (integrable_const _) integrable_pi_fin_one_rademacher, integral_const,
      probReal_univ, one_smul, integral_pi_fin_one_rademacher, add_zero]
  have hvar1 : hoeffdingVarComp fairBoolMeasure h 1 = 1 := by
    rw [hoeffdingVarComp_def]; simp_rw [hcomp1]
    have hsq : ∀ x : Fin 1 → Bool, (rademacherBool (x 0)) ^ 2 = 1 := fun x ↦ by
      cases h0 : x 0 <;> norm_num [h0]
    simp [hsq, probReal_univ]
  have hcomp2 (x : Fin 2 → Bool) : hoeffdingComp fairBoolMeasure h 2 x = 0 := by
    rw [hoeffdingComp_two_fin_two, hmean, add_zero]
    have hm1 (t : Bool) : ∫ u, h ![t, u] ∂fairBoolMeasure = rademacherBool t := by
      simp [h, integral_fairBoolMeasure]; ring
    rw [hm1 (x 0), hm1 (x 1)]; dsimp [h]; ring
  have hvar2 : hoeffdingVarComp fairBoolMeasure h 2 = 0 := by simp [hoeffdingVarComp_def, hcomp2]
  have hvarU : Var[fun x : Fin 3 → Bool ↦ empiricalUStat 2 h x;
      Measure.pi fun _ : Fin 3 ↦ fairBoolMeasure] = 4 / 3 := by
    rw [variance_empiricalUStat_pi_eq_sum_hoeffdingVarComp fairBoolMeasure (by decide) hsym hmem,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), hvar1, hvar2]; norm_num
  exact ⟨fairBoolMeasure, h, inferInstance, hsym, hmem, by norm_num [hvar1], hvar2, hvarU⟩

end VarianceFormula

end ProbabilityTheory
