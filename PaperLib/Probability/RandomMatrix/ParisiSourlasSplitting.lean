/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.ParisiSourlasGaussian

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import PaperLib.Probability.RandomMatrix.ParisiSourlasColumns

/-!
# Bosonic and Grassmann Splitting for Parisi--Sourlas Wishart Reduction

Coordinate-splitting continuous linear equivalence `bosonSplitCLE`, Grassmann index-splitting
equivalence `grassmannSplitEquiv`, column-splitting Wishart additivity (`wishart_split_{P,Q,R,S}`),
and zero-step projection lemmas (`projLeft_stepWishart_zero`) for Dyson rectangular Wishart
supermatrices across all three symmetry classes $\beta \in \{1, 2, 4\}$.

## Main definitions

* `PaperLib.ProbabilityTheory.dysonCanonicalRect`: canonical Grassmann-generator rectangular Dyson
  supermatrix over `ComplexGrassmannAlgebra (a * d + b * c)`.
* `PaperLib.ProbabilityTheory.bosonSplitCLE`: measure-preserving continuous linear equivalence
  splitting `DysonRectBosonCoord β (a + β.gamma1) (b + β.gamma2) c d` into
  `DysonRectBosonCoord β a b c d × DysonStepBosonCoord β c d`.
* `PaperLib.ProbabilityTheory.grassmannSplitEquiv`: equivalence splitting the Grassmann pair
  indices of `(a + β.gamma1, b + β.gamma2)` into `(a, b)` plus the elementary step block.

## Main results

* `PaperLib.ProbabilityTheory.measurePreserving_bosonSplitCLE`: `bosonSplitCLE` preserves
  Lebesgue measure.
* `PaperLib.ProbabilityTheory.wishart_split_P`, `PaperLib.ProbabilityTheory.wishart_split_Q`,
  `PaperLib.ProbabilityTheory.wishart_split_R`, `PaperLib.ProbabilityTheory.wishart_split_S`:
  entrywise additivity of the Wick-rotated Wishart supermatrix under
  `(bosonSplitCLE, grassmannSplitEquiv)`.
* `PaperLib.ProbabilityTheory.projLeft_stepWishart_zero`: the left Grassmann projection
  annihilates the step Wishart supermatrix at $u = 0$.

## References

* G. Parisi and N. Sourlas, *Random Magnetic Fields, Supersymmetry, and Negative Dimensions*,
  Phys. Rev. Lett. **43** (1979), 744--745, doi:10.1103/physrevlett.43.744.
* M. Kieburg, H. Kohler, and T. Guhr, *Integration of Grassmann variables over invariant functions
  on flat superspaces*, J. Math. Phys. **50** (2009), 013528, doi:10.1063/1.3049630.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Superalgebra PaperLib.Superalgebra
open scoped BigOperators ExteriorAlgebra Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Bosonic Splitting CLE and Grassmann Index Splitting -/

/-- Canonical rectangular $(\gamma_2 c \mid \gamma_1 d) \times (\gamma_2 a \mid \gamma_1 b)$ Dyson
supermatrix over `ComplexGrassmannAlgebra (a * d + b * c)` with standard odd coordinate generators
$\chi_{mn}, \chi_{mn}^*$ and $\zeta_{mn}, \zeta_{mn}^*$. -/
@[expose] def dysonCanonicalRect (β : DysonIndex) (a b c d : ℕ)
    (xy : DysonRectBosonCoord β a b c d) :
    RectSupermatrix (grassmannGrading (a * d + b * c))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)) :=
  let K := a * d + b * c
  dysonRectSupermatrix β a b c d K xy
    (fun m n ↦ ⟨grassmannGen K (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n)))),
      grassmannGen_mem_one K _⟩)
    (fun m n ↦ ⟨grassmannConjGen K (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n)))),
      grassmannConjGen_mem_one K _⟩)
    (fun m n ↦ ⟨grassmannGen K (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n)))),
      grassmannGen_mem_one K _⟩)
    (fun m n ↦ ⟨grassmannConjGen K (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n)))),
      grassmannConjGen_mem_one K _⟩)

private def finArrowSplitCLE (m n : ℕ) (α : Type*) [NormedAddCommGroup α] [NormedSpace ℝ α] :
    ((Fin m → α) × (Fin n → α)) ≃L[ℝ] (Fin (m + n) → α) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun f :=
    (fun j ↦ f (finSumFinEquiv (Sum.inl j)), fun k ↦ f (finSumFinEquiv (Sum.inr k)))
  left_inv p := by ext i <;> simp
  right_inv f := by
    ext i
    dsimp only
    rcases hi : finSumFinEquiv.symm i with j | k
    · have h : finSumFinEquiv (Sum.inl j) = i := by
        simpa [hi] using finSumFinEquiv.apply_symm_apply i
      simpa using congrArg f h
    · have h : finSumFinEquiv (Sum.inr k) = i := by
        simpa [hi] using finSumFinEquiv.apply_symm_apply i
      simpa using congrArg f h
  map_add' p q := by ext i; simp only [Pi.add_apply]; cases finSumFinEquiv.symm i <;> rfl
  map_smul' c p := by
    ext i; simp only [RingHom.id_apply, Pi.smul_apply]; cases finSumFinEquiv.symm i <;> rfl
  continuous_toFun := continuous_pi fun i ↦ by
    cases finSumFinEquiv.symm i with
    | inl j => exact (continuous_apply j).comp continuous_fst
    | inr k => exact (continuous_apply k).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun j ↦ continuous_apply (finSumFinEquiv (Sum.inl j))).prodMk
      (continuous_pi fun k ↦ continuous_apply (finSumFinEquiv (Sum.inr k)))

private lemma measurePreserving_finArrowSplitCLE (m n : ℕ) (α : Type*)
    [NormedAddCommGroup α] [NormedSpace ℝ α] [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] :
    MeasurePreserving (finArrowSplitCLE m n α) volume volume := by
  have h1 := volume_measurePreserving_piCongrLeft (fun _ : Fin (m + n) ↦ α) finSumFinEquiv
  have h2 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n ↦ α)
  have hcomp := h1.comp h2
  have heq : ⇑(finArrowSplitCLE m n α) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) ↦ α) finSumFinEquiv) ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ α)).symm := by
    funext p; ext i
    rw [← finSumFinEquiv.apply_symm_apply i]
    simp only [finArrowSplitCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
    cases finSumFinEquiv.symm i <;> rfl
  rw [heq]
  exact hcomp

private def prodProdProdCommCLE (A B C D : Type*)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup D] [NormedSpace ℝ D] :
    ((A × B) × (C × D)) ≃L[ℝ] ((A × C) × (B × D)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  continuous_invFun :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

private lemma measurePreserving_prodProdProdCommCLE (A B C D : Type*)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure C)] [SigmaFinite (volume : Measure D)] :
    MeasurePreserving (prodProdProdCommCLE A B C D) volume volume := by
  have h1 : MeasurePreserving (Equiv.prodAssoc A B (C × D)) volume volume :=
    MeasureTheory.measurePreserving_prodAssoc volume volume volume
  have h2 : MeasurePreserving
      (Prod.map (id : A → A) (Equiv.prodAssoc B C D).symm) volume volume :=
    (MeasurePreserving.id volume).prod
      (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm
  have h3 : MeasurePreserving
      (Prod.map (id : A → A) (Prod.map (Prod.swap : B × C → C × B) (id : D → D)))
      volume volume :=
    (MeasurePreserving.id volume).prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure B))
        (ν := (volume : Measure C))).prod (MeasurePreserving.id volume))
  have h4 : MeasurePreserving
      (Prod.map (id : A → A) (Equiv.prodAssoc C B D)) volume volume :=
    (MeasurePreserving.id volume).prod
      (MeasureTheory.measurePreserving_prodAssoc volume volume volume)
  have h5 : MeasurePreserving (Equiv.prodAssoc A C (B × D)).symm volume volume :=
    (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm
  have hcomp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  have heq : ⇑(prodProdProdCommCLE A B C D) =
      ⇑(Equiv.prodAssoc A C (B × D)).symm ∘
        Prod.map id ⇑(Equiv.prodAssoc C B D) ∘
          Prod.map id (Prod.map Prod.swap id) ∘
            Prod.map id ⇑(Equiv.prodAssoc B C D).symm ∘
              ⇑(Equiv.prodAssoc A B (C × D)) := by
    funext ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  rw [heq]
  exact hcomp

/-- Continuous linear equivalence splitting the `(a + γ₁, b + γ₂)` bosonic coordinates into
`(a, b)` coordinates and the elementary `(γ₁, γ₂)` step coordinates. -/
def bosonSplitCLE (β : DysonIndex) (a b c d : ℕ) :
    (DysonRectBosonCoord β a b c d × DysonStepBosonCoord β c d) ≃L[ℝ]
      DysonRectBosonCoord β (a + β.gamma1) (b + β.gamma2) c d :=
  (prodProdProdCommCLE _ _ _ _).trans
    ((finArrowSplitCLE a β.gamma1 (Fin c → Fin β → ℝ)).prodCongr
      (finArrowSplitCLE b β.gamma2 (Fin d → Fin β.dual → ℝ)))

/-- `bosonSplitCLE` maps the zero coordinate pair to zero. -/
@[simp] theorem bosonSplitCLE_zero (β : DysonIndex) (a b c d : ℕ) :
    bosonSplitCLE β a b c d 0 = 0 := map_zero _

private lemma measurePreserving_prod_of_sigmaFinite {A₁ A₂ B C₁ C₂ D : Type*}
    [MeasureSpace A₁] [MeasureSpace A₂] [MeasureSpace B]
    [MeasureSpace C₁] [MeasureSpace C₂] [MeasureSpace D]
    [SigmaFinite (volume : Measure A₁)] [SigmaFinite (volume : Measure A₂)]
    [SigmaFinite (volume : Measure C₁)] [SigmaFinite (volume : Measure C₂)]
    {f : A₁ × A₂ → B} {g : C₁ × C₂ → D}
    (hf : MeasurePreserving f volume volume) (hg : MeasurePreserving g volume volume) :
    MeasurePreserving (Prod.map f g) volume volume :=
  hf.prod hg

theorem measurePreserving_bosonSplitCLE (β : DysonIndex) (a b c d : ℕ) :
    MeasurePreserving (bosonSplitCLE β a b c d) volume volume := by
  have h1 := measurePreserving_prodProdProdCommCLE
    (Fin a → Fin c → Fin β → ℝ) (Fin b → Fin d → Fin β.dual → ℝ)
    (Fin β.gamma1 → Fin c → Fin β → ℝ) (Fin β.gamma2 → Fin d → Fin β.dual → ℝ)
  have h2 := measurePreserving_prod_of_sigmaFinite
    (measurePreserving_finArrowSplitCLE a β.gamma1 (Fin c → Fin β → ℝ))
    (measurePreserving_finArrowSplitCLE b β.gamma2 (Fin d → Fin β.dual → ℝ))
  exact h2.comp h1

private lemma bosonSplitCLE_fst_inl (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d) (m : Fin a) :
    (bosonSplitCLE β a b c d (xy₀, u)).1 (Fin.castAdd β.gamma1 m) = xy₀.1 m := by
  have h : Fin.castAdd β.gamma1 m = finSumFinEquiv (Sum.inl m) := rfl
  rw [h]; simp [bosonSplitCLE, prodProdProdCommCLE, finArrowSplitCLE]

private lemma bosonSplitCLE_fst_inr (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d) (m : Fin β.gamma1) :
    (bosonSplitCLE β a b c d (xy₀, u)).1 (Fin.natAdd a m) = u.1 m := by
  have h : Fin.natAdd a m = finSumFinEquiv (Sum.inr m) := rfl
  rw [h]; simp [bosonSplitCLE, prodProdProdCommCLE, finArrowSplitCLE]

private lemma bosonSplitCLE_snd_inl (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d) (m : Fin b) :
    (bosonSplitCLE β a b c d (xy₀, u)).2 (Fin.castAdd β.gamma2 m) = xy₀.2 m := by
  have h : Fin.castAdd β.gamma2 m = finSumFinEquiv (Sum.inl m) := rfl
  rw [h]; simp [bosonSplitCLE, prodProdProdCommCLE, finArrowSplitCLE]

private lemma bosonSplitCLE_snd_inr (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d) (m : Fin β.gamma2) :
    (bosonSplitCLE β a b c d (xy₀, u)).2 (Fin.natAdd b m) = u.2 m := by
  have h : Fin.natAdd b m = finSumFinEquiv (Sum.inr m) := rfl
  rw [h]; simp [bosonSplitCLE, prodProdProdCommCLE, finArrowSplitCLE]

/-- Equivalence splitting the Grassmann generator indices of `(a + γ₁, b + γ₂)` into the
`(a, b)` indices followed by the elementary step block indices `dysonStepGrassmannRank β c d`. -/
def grassmannSplitEquiv (β : DysonIndex) (a b c d : ℕ) :
    Fin ((a + β.gamma1) * d + (b + β.gamma2) * c) ≃
      Fin ((a * d + b * c) + dysonStepGrassmannRank β c d) :=
  let eChi : Fin ((a + β.gamma1) * d) ≃ Fin (a * d) ⊕ Fin (β.gamma1 * d) :=
    finProdFinEquiv.symm.trans <|
      (finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin d))).trans <|
        (Equiv.sumProdDistrib (Fin a) (Fin β.gamma1) (Fin d)).trans <|
          finProdFinEquiv.sumCongr finProdFinEquiv
  let eZeta : Fin ((b + β.gamma2) * c) ≃ Fin (b * c) ⊕ Fin (β.gamma2 * c) :=
    finProdFinEquiv.symm.trans <|
      (finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin c))).trans <|
        (Equiv.sumProdDistrib (Fin b) (Fin β.gamma2) (Fin c)).trans <|
          finProdFinEquiv.sumCongr finProdFinEquiv
  finSumFinEquiv.symm.trans <|
    (eChi.sumCongr eZeta).trans <|
      (Equiv.sumSumSumComm _ _ _ _).trans <|
        (finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv

private lemma grassmannSplitEquiv_chi_inl (β : DysonIndex) (a b c d : ℕ)
    (m : Fin a) (n : Fin d) :
    grassmannSplitEquiv β a b c d
        (Fin.castAdd ((b + β.gamma2) * c) (finProdFinEquiv (Fin.castAdd β.gamma1 m, n))) =
      finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n))))) := by
  change grassmannSplitEquiv β a b c d
      (finSumFinEquiv (Sum.inl (finProdFinEquiv (finSumFinEquiv (Sum.inl m), n)))) = _
  simp [grassmannSplitEquiv]

private lemma grassmannSplitEquiv_chi_inr (β : DysonIndex) (a b c d : ℕ)
    (m : Fin β.gamma1) (n : Fin d) :
    grassmannSplitEquiv β a b c d
        (Fin.castAdd ((b + β.gamma2) * c) (finProdFinEquiv (Fin.natAdd a m, n))) =
      rightChiIdx β (a * d + b * c) c d m n := by
  change grassmannSplitEquiv β a b c d
      (finSumFinEquiv (Sum.inl (finProdFinEquiv (finSumFinEquiv (Sum.inr m), n)))) = _
  simp [grassmannSplitEquiv, rightChiIdx_def]

private lemma grassmannSplitEquiv_zeta_inl (β : DysonIndex) (a b c d : ℕ)
    (m : Fin b) (n : Fin c) :
    grassmannSplitEquiv β a b c d
        (Fin.natAdd ((a + β.gamma1) * d) (finProdFinEquiv (Fin.castAdd β.gamma2 m, n))) =
      finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n))))) := by
  change grassmannSplitEquiv β a b c d
      (finSumFinEquiv (Sum.inr (finProdFinEquiv (finSumFinEquiv (Sum.inl m), n)))) = _
  simp [grassmannSplitEquiv]

private lemma grassmannSplitEquiv_zeta_inr (β : DysonIndex) (a b c d : ℕ)
    (m : Fin β.gamma2) (n : Fin c) :
    grassmannSplitEquiv β a b c d
        (Fin.natAdd ((a + β.gamma1) * d) (finProdFinEquiv (Fin.natAdd b m, n))) =
      rightZetaIdx β (a * d + b * c) c d m n := by
  change grassmannSplitEquiv β a b c d
      (finSumFinEquiv (Sum.inr (finProdFinEquiv (finSumFinEquiv (Sum.inr m), n)))) = _
  simp [grassmannSplitEquiv, rightZetaIdx_def]

/-! ### Section 2: Column-Splitting Additivity of Wick-Rotated Wishart Supermatrices -/

private def sumTwoSplit (m n : ℕ) : (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) ≃
    Fin (m + n) ⊕ Fin (m + n) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (Fin.castAdd n i)
    | Sum.inl (Sum.inr i) => Sum.inr (Fin.castAdd n i)
    | Sum.inr (Sum.inl j) => Sum.inl (Fin.natAdd m j)
    | Sum.inr (Sum.inr j) => Sum.inr (Fin.natAdd m j)
  invFun
    | Sum.inl k => match finSumFinEquiv.symm k with
      | Sum.inl i => Sum.inl (Sum.inl i)
      | Sum.inr j => Sum.inr (Sum.inl j)
    | Sum.inr k => match finSumFinEquiv.symm k with
      | Sum.inl i => Sum.inl (Sum.inr i)
      | Sum.inr j => Sum.inr (Sum.inr j)
  left_inv x := by
    rcases x with (i | i) | (j | j)
    · have h : Fin.castAdd n i = finSumFinEquiv (Sum.inl i) := rfl
      dsimp only; rw [h, Equiv.symm_apply_apply]
    · have h : Fin.castAdd n i = finSumFinEquiv (Sum.inl i) := rfl
      dsimp only; rw [h, Equiv.symm_apply_apply]
    · have h : Fin.natAdd m j = finSumFinEquiv (Sum.inr j) := rfl
      dsimp only; rw [h, Equiv.symm_apply_apply]
    · have h : Fin.natAdd m j = finSumFinEquiv (Sum.inr j) := rfl
      dsimp only; rw [h, Equiv.symm_apply_apply]
  right_inv y := by
    rcases y with k | k
    · dsimp only
      cases hk : finSumFinEquiv.symm k with
      | inl i =>
        have h : Fin.castAdd n i = k := by simpa [hk] using finSumFinEquiv.apply_symm_apply k
        simp [h]
      | inr j =>
        have h : Fin.natAdd m j = k := by simpa [hk] using finSumFinEquiv.apply_symm_apply k
        simp [h]
    · dsimp only
      cases hk : finSumFinEquiv.symm k with
      | inl i =>
        have h : Fin.castAdd n i = k := by simpa [hk] using finSumFinEquiv.apply_symm_apply k
        simp [h]
      | inr j =>
        have h : Fin.natAdd m j = k := by simpa [hk] using finSumFinEquiv.apply_symm_apply k
        simp [h]

private def colSplitBos (β : DysonIndex) (a : ℕ) :
    Fin (β.gamma2 * a) ⊕ Fin (β.gamma2 * β.gamma1) ≃ Fin (β.gamma2 * (a + β.gamma1)) :=
  if h4 : (β : ℕ) = 4 then
    let e0 : Fin (β.gamma2 * a) ≃ Fin a ⊕ Fin a :=
      (finCongr (by simp [DysonIndex.gamma2_def, h4])).symm.trans (dysonSplitEquiv a).symm
    let e1 : Fin (β.gamma2 * β.gamma1) ≃ Fin β.gamma1 ⊕ Fin β.gamma1 :=
      (finCongr (by simp [DysonIndex.gamma2_def, h4])).symm.trans (dysonSplitEquiv β.gamma1).symm
    let eTot : Fin (a + β.gamma1) ⊕ Fin (a + β.gamma1) ≃ Fin (β.gamma2 * (a + β.gamma1)) :=
      (dysonSplitEquiv (a + β.gamma1)).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
    (e0.sumCongr e1).trans ((sumTwoSplit a β.gamma1).trans eTot)
  else
    have hg2 : β.gamma2 = 1 := by
      rcases β.eq_cases with h | h | h
      · rw [h]; rfl
      · rw [h]; rfl
      · exact absurd (by rw [h]; rfl) h4
    ((finCongr (by rw [hg2, one_mul])).symm.sumCongr
      (finCongr (by rw [hg2, one_mul])).symm).trans <|
        finSumFinEquiv.trans (finCongr (by rw [hg2, one_mul]))

private def colSplitFerm (β : DysonIndex) (b : ℕ) :
    Fin (β.gamma1 * b) ⊕ Fin (β.gamma1 * β.gamma2) ≃ Fin (β.gamma1 * (b + β.gamma2)) :=
  if h1 : (β : ℕ) = 1 then
    let e0 : Fin (β.gamma1 * b) ≃ Fin b ⊕ Fin b :=
      (finCongr (by simp [DysonIndex.gamma1_def, h1])).symm.trans (dysonSplitEquiv b).symm
    let e1 : Fin (β.gamma1 * β.gamma2) ≃ Fin β.gamma2 ⊕ Fin β.gamma2 :=
      (finCongr (by simp [DysonIndex.gamma1_def, h1])).symm.trans (dysonSplitEquiv β.gamma2).symm
    let eTot : Fin (b + β.gamma2) ⊕ Fin (b + β.gamma2) ≃ Fin (β.gamma1 * (b + β.gamma2)) :=
      (dysonSplitEquiv (b + β.gamma2)).trans (finCongr (by simp [DysonIndex.gamma1_def, h1]))
    (e0.sumCongr e1).trans ((sumTwoSplit b β.gamma2).trans eTot)
  else
    have hg1 : β.gamma1 = 1 := by
      rcases β.eq_cases with h | h | h
      · exact absurd (by rw [h]; rfl) h1
      · rw [h]; rfl
      · rw [h]; rfl
    ((finCongr (by rw [hg1, one_mul])).symm.sumCongr
      (finCongr (by rw [hg1, one_mul])).symm).trans <|
        finSumFinEquiv.trans (finCongr (by rw [hg1, one_mul]))

private lemma permMap_P_inl (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i : Fin (β.gamma2 * c)) (k₀ : Fin (β.gamma2 * a)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
          (bosonSplitCLE β a b c d (xy₀, u))).P i (colSplitBos β a (Sum.inl k₀))).1 =
      ExteriorAlgebra.map (grassmannEmbedLeftLin (a * d + b * c) (dysonStepGrassmannRank β c d))
        ((dysonCanonicalRect β a b c d xy₀).P i k₀).1 := by
  simp only [dysonCanonicalRect, dysonRectSupermatrix_def, Matrix.map_apply, coe_evenOfScalar,
    AlgHom.commutes]
  congr 1
  rcases β.eq_cases with rfl | rfl | rfl
  · simp [dysonBosonicRectBlock_def, colSplitBos, bosonSplitCLE_fst_inl]
  · simp [dysonBosonicRectBlock_def, colSplitBos, bosonSplitCLE_fst_inl]
  · simp only [dysonBosonicRectBlock_def, colSplitBos, DysonIndex.symplectic_val,
      show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv a).symm (Fin.cast (by simp [DysonIndex.gamma2_def]) k₀) <;>
      cases (dysonSplitEquiv c).symm (Fin.cast (by simp [DysonIndex.gamma2_def]) i) <;>
      simp [sumTwoSplit, bosonSplitCLE_fst_inl]

private lemma permMap_P_inr (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i : Fin (β.gamma2 * c)) (k₁ : Fin (β.gamma2 * β.gamma1)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
          (bosonSplitCLE β a b c d (xy₀, u))).P i (colSplitBos β a (Sum.inr k₁))).1 =
      ((dysonStepRectSupermatrix β (a * d + b * c) c d u).P i k₁).1 := by
  simp only [dysonCanonicalRect, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
    Matrix.map_apply, coe_evenOfScalar, AlgHom.commutes]
  congr 1
  rcases β.eq_cases with rfl | rfl | rfl
  · simp [dysonBosonicRectBlock_def, colSplitBos, bosonSplitCLE_fst_inr]
  · simp [dysonBosonicRectBlock_def, colSplitBos, bosonSplitCLE_fst_inr]
  · simp only [dysonBosonicRectBlock_def, colSplitBos, DysonIndex.symplectic_val,
      show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv DysonIndex.symplectic.gamma1).symm
        (Fin.cast (by simp [DysonIndex.gamma2_def]) k₁) <;>
      cases (dysonSplitEquiv c).symm (Fin.cast (by simp [DysonIndex.gamma2_def]) i) <;>
      simp [sumTwoSplit, bosonSplitCLE_fst_inr]

private lemma permMap_S_inl (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i : Fin (β.gamma1 * d)) (l₀ : Fin (β.gamma1 * b)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
          (bosonSplitCLE β a b c d (xy₀, u))).S i (colSplitFerm β b (Sum.inl l₀))).1 =
      ExteriorAlgebra.map (grassmannEmbedLeftLin (a * d + b * c) (dysonStepGrassmannRank β c d))
        ((dysonCanonicalRect β a b c d xy₀).S i l₀).1 := by
  simp only [dysonCanonicalRect, dysonRectSupermatrix_def, Matrix.map_apply, coe_evenOfScalar,
    AlgHom.commutes]
  congr 1
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonFermionicRectBlock_def, colSplitFerm, DysonIndex.orthogonal_val, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv b).symm (Fin.cast (by simp [DysonIndex.gamma1_def]) l₀) <;>
      cases (dysonSplitEquiv d).symm (Fin.cast (by simp [DysonIndex.gamma1_def]) i) <;>
      simp [sumTwoSplit, bosonSplitCLE_snd_inl]
  · simp [dysonFermionicRectBlock_def, colSplitFerm, bosonSplitCLE_snd_inl]
  · simp [dysonFermionicRectBlock_def, colSplitFerm, bosonSplitCLE_snd_inl]

private lemma permMap_S_inr (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i : Fin (β.gamma1 * d)) (l₁ : Fin (β.gamma1 * β.gamma2)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
          (bosonSplitCLE β a b c d (xy₀, u))).S i (colSplitFerm β b (Sum.inr l₁))).1 =
      ((dysonStepRectSupermatrix β (a * d + b * c) c d u).S i l₁).1 := by
  simp only [dysonCanonicalRect, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
    Matrix.map_apply, coe_evenOfScalar, AlgHom.commutes]
  congr 1
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonFermionicRectBlock_def, colSplitFerm, DysonIndex.orthogonal_val, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv DysonIndex.orthogonal.gamma2).symm
        (Fin.cast (by simp [DysonIndex.gamma1_def]) l₁) <;>
      cases (dysonSplitEquiv d).symm (Fin.cast (by simp [DysonIndex.gamma1_def]) i) <;>
      simp [sumTwoSplit, bosonSplitCLE_snd_inr]
  · simp [dysonFermionicRectBlock_def, colSplitFerm, bosonSplitCLE_snd_inr]
  · simp [dysonFermionicRectBlock_def, colSplitFerm, bosonSplitCLE_snd_inr]

private lemma permMap_Q_inl (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i : Fin (β.gamma2 * c)) (l₀ : Fin (β.gamma1 * b)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
          (bosonSplitCLE β a b c d (xy₀, u))).Q i (colSplitFerm β b (Sum.inl l₀))).1 =
      ExteriorAlgebra.map (grassmannEmbedLeftLin (a * d + b * c) (dysonStepGrassmannRank β c d))
        ((dysonCanonicalRect β a b c d xy₀).Q i l₀).1 := by
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonCanonicalRect, dysonRectSupermatrix_def, dysonOddRightBlock_def, colSplitFerm,
      DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv b).symm (Fin.cast (by simp [DysonIndex.gamma1_def]) l₀) <;>
      simp [sumTwoSplit, grassmannPermMap_gen, grassmannPermMap_conjGen, grassmannEmbedLeft_gen,
        grassmannEmbedLeft_conjGen, grassmannSplitEquiv_zeta_inl]
  · simp [dysonCanonicalRect, dysonRectSupermatrix_def, dysonOddRightBlock_def, colSplitFerm,
      grassmannPermMap_conjGen, grassmannEmbedLeft_conjGen, grassmannSplitEquiv_zeta_inl]
  · simp only [dysonCanonicalRect, dysonRectSupermatrix_def, dysonOddRightBlock_def, colSplitFerm,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv c).symm (Fin.cast (by simp [DysonIndex.gamma2_def]) i) <;>
      simp [grassmannPermMap_gen, grassmannPermMap_conjGen, grassmannEmbedLeft_gen,
        grassmannEmbedLeft_conjGen, grassmannSplitEquiv_zeta_inl]

private lemma permMap_Q_inr (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i : Fin (β.gamma2 * c)) (l₁ : Fin (β.gamma1 * β.gamma2)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
          (bosonSplitCLE β a b c d (xy₀, u))).Q i (colSplitFerm β b (Sum.inr l₁))).1 =
      ((dysonStepRectSupermatrix β (a * d + b * c) c d u).Q i l₁).1 := by
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonCanonicalRect, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddRightBlock_def, colSplitFerm, DysonIndex.orthogonal_val, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv DysonIndex.orthogonal.gamma2).symm
        (Fin.cast (by simp [DysonIndex.gamma1_def]) l₁) <;>
      simp [sumTwoSplit, grassmannPermMap_gen, grassmannPermMap_conjGen,
        grassmannSplitEquiv_zeta_inr]
  · simp [dysonCanonicalRect, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddRightBlock_def, colSplitFerm, grassmannPermMap_conjGen,
      grassmannSplitEquiv_zeta_inr]
  · simp only [dysonCanonicalRect, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddRightBlock_def, colSplitFerm, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
      show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv c).symm (Fin.cast (by simp [DysonIndex.gamma2_def]) i) <;>
      simp [grassmannPermMap_gen, grassmannPermMap_conjGen, grassmannSplitEquiv_zeta_inr]

private lemma permMap_R_inl (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i : Fin (β.gamma1 * d)) (k₀ : Fin (β.gamma2 * a)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
          (bosonSplitCLE β a b c d (xy₀, u))).R i (colSplitBos β a (Sum.inl k₀))).1 =
      ExteriorAlgebra.map (grassmannEmbedLeftLin (a * d + b * c) (dysonStepGrassmannRank β c d))
        ((dysonCanonicalRect β a b c d xy₀).R i k₀).1 := by
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonCanonicalRect, dysonRectSupermatrix_def, dysonOddLeftBlock_def, colSplitBos,
      DysonIndex.orthogonal_val, ↓reduceDIte, show ¬(1 = 4) by decide, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv d).symm (Fin.cast (by simp [DysonIndex.gamma1_def]) i) <;>
      simp [grassmannPermMap_gen, grassmannPermMap_conjGen, grassmannEmbedLeft_gen,
        grassmannEmbedLeft_conjGen, grassmannSplitEquiv_chi_inl]
  · simp [dysonCanonicalRect, dysonRectSupermatrix_def, dysonOddLeftBlock_def, colSplitBos,
      grassmannPermMap_conjGen, grassmannEmbedLeft_conjGen, grassmannSplitEquiv_chi_inl]
  · simp only [dysonCanonicalRect, dysonRectSupermatrix_def, dysonOddLeftBlock_def, colSplitBos,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv a).symm (Fin.cast (by simp [DysonIndex.gamma2_def]) k₀) <;>
      simp [sumTwoSplit, grassmannPermMap_gen, grassmannPermMap_conjGen, grassmannEmbedLeft_gen,
        grassmannEmbedLeft_conjGen, grassmannSplitEquiv_chi_inl]

private lemma permMap_R_inr (β : DysonIndex) (a b c d : ℕ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i : Fin (β.gamma1 * d)) (k₁ : Fin (β.gamma2 * β.gamma1)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
          (bosonSplitCLE β a b c d (xy₀, u))).R i (colSplitBos β a (Sum.inr k₁))).1 =
      ((dysonStepRectSupermatrix β (a * d + b * c) c d u).R i k₁).1 := by
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonCanonicalRect, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddLeftBlock_def, colSplitBos, DysonIndex.orthogonal_val, ↓reduceDIte,
      show ¬(1 = 4) by decide, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_trans_apply,
      finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv d).symm (Fin.cast (by simp [DysonIndex.gamma1_def]) i) <;>
      simp [grassmannPermMap_gen, grassmannPermMap_conjGen, grassmannSplitEquiv_chi_inr]
  · simp [dysonCanonicalRect, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddLeftBlock_def, colSplitBos, grassmannPermMap_conjGen, grassmannSplitEquiv_chi_inr]
  · simp only [dysonCanonicalRect, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddLeftBlock_def, colSplitBos, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
      show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    cases (dysonSplitEquiv DysonIndex.symplectic.gamma1).symm
        (Fin.cast (by simp [DysonIndex.gamma2_def]) k₁) <;>
      simp [sumTwoSplit, grassmannPermMap_gen, grassmannPermMap_conjGen,
        grassmannSplitEquiv_chi_inr]

private lemma map_superStar_of_gens {K K' : ℕ}
    (L : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] (Fin K' ⊕ Fin K' → ℂ))
    (hgen : ∀ p : Fin K, ExteriorAlgebra.map L (superStar (grassmannGen K p)) =
      superStar (ExteriorAlgebra.map L (grassmannGen K p)))
    (hcgen : ∀ p : Fin K, ExteriorAlgebra.map L (superStar (grassmannConjGen K p)) =
      superStar (ExteriorAlgebra.map L (grassmannConjGen K p)))
    (w : ComplexGrassmannAlgebra K) :
    ExteriorAlgebra.map L (superStar w) = superStar (ExteriorAlgebra.map L w) := by
  refine ExteriorAlgebra.induction (C := fun x ↦
    ExteriorAlgebra.map L (superStar x) = superStar (ExteriorAlgebra.map L x)) ?_ ?_ ?_ ?_ w
  · intro c
    simp only [superStar_algebraMap, AlgHom.commutes]
  · intro v
    have hv : v = ∑ p : Fin K, v (Sum.inl p) • Pi.single (Sum.inl p) (1 : ℂ) +
        ∑ p : Fin K, v (Sum.inr p) • Pi.single (Sum.inr p) (1 : ℂ) := by
      ext i; cases i <;> simp [Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_add, map_sum, map_smul, superStar_add_elem, superStar_sum,
      superStar_smul_elem]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← grassmannGen_def, hgen p]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← grassmannConjGen_def, hcgen p]
  · intro x y hx hy
    rw [superStar_mul_elem, map_mul, map_mul, superStar_mul_elem, hx, hy]
  · intro x y hx hy
    rw [superStar_add_elem, map_add, map_add, superStar_add_elem, hx, hy]

private lemma map_superStar_perm {K K' : ℕ} (σ : Fin K ≃ Fin K')
    (w : ComplexGrassmannAlgebra K) :
    ExteriorAlgebra.map (grassmannPermLin σ) (superStar w) =
      superStar (ExteriorAlgebra.map (grassmannPermLin σ) w) :=
  map_superStar_of_gens (grassmannPermLin σ)
    (fun p ↦ by rw [superStar_grassmannGen, grassmannPermMap_conjGen, grassmannPermMap_gen,
      superStar_grassmannGen])
    (fun p ↦ by rw [superStar_grassmannConjGen, map_neg, grassmannPermMap_gen,
      grassmannPermMap_conjGen, superStar_grassmannConjGen])
    w

private lemma map_superStar_embedLeft (K₀ K₁ : ℕ) (w : ComplexGrassmannAlgebra K₀) :
    ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) (superStar w) =
      superStar (ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) w) :=
  map_superStar_of_gens (grassmannEmbedLeftLin K₀ K₁)
    (fun p ↦ by rw [superStar_grassmannGen, grassmannEmbedLeft_conjGen, grassmannEmbedLeft_gen,
      superStar_grassmannGen])
    (fun p ↦ by rw [superStar_grassmannConjGen, map_neg, grassmannEmbedLeft_gen,
      grassmannEmbedLeft_conjGen, superStar_grassmannConjGen])
    w

theorem wishart_split_P (β : DysonIndex) (a b c d : ℕ) (ψ : ℝ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i j : Fin (β.gamma2 * c)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonWickWishartSupermatrix β
          (dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
            (bosonSplitCLE β a b c d (xy₀, u))) ψ).P i j).1 =
      ExteriorAlgebra.map (grassmannEmbedLeftLin (a * d + b * c) (dysonStepGrassmannRank β c d))
        ((dysonWickWishartSupermatrix β (dysonCanonicalRect β a b c d xy₀) ψ).P i j).1 +
        ((dysonStepWishartSupermatrix β (a * d + b * c) c d ψ u).P i j).1 := by
  simp only [dysonStepWishartSupermatrix_def, dysonWickWishart_P_apply, map_smul, map_add, map_sum,
    map_mul, map_neg, map_superStar_perm, map_superStar_embedLeft]
  rw [← Fintype.sum_equiv (colSplitBos β a) _ _ (fun _ ↦ rfl),
    ← Fintype.sum_equiv (colSplitFerm β b) _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [permMap_P_inl, permMap_P_inr, permMap_Q_inl, permMap_Q_inr]
  rw [← smul_add]
  congr 1
  abel

theorem wishart_split_Q (β : DysonIndex) (a b c d : ℕ) (ψ : ℝ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i : Fin (β.gamma2 * c)) (j : Fin (β.gamma1 * d)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonWickWishartSupermatrix β
          (dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
            (bosonSplitCLE β a b c d (xy₀, u))) ψ).Q i j).1 =
      ExteriorAlgebra.map (grassmannEmbedLeftLin (a * d + b * c) (dysonStepGrassmannRank β c d))
        ((dysonWickWishartSupermatrix β (dysonCanonicalRect β a b c d xy₀) ψ).Q i j).1 +
        ((dysonStepWishartSupermatrix β (a * d + b * c) c d ψ u).Q i j).1 := by
  simp only [dysonStepWishartSupermatrix_def, dysonWickWishart_Q_apply, map_smul, map_add, map_sum,
    map_mul, map_superStar_perm, map_superStar_embedLeft]
  rw [← Fintype.sum_equiv (colSplitBos β a) _ _ (fun _ ↦ rfl),
    ← Fintype.sum_equiv (colSplitFerm β b) _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [permMap_P_inl, permMap_P_inr, permMap_R_inl, permMap_R_inr,
    permMap_Q_inl, permMap_Q_inr, permMap_S_inl, permMap_S_inr]
  rw [← smul_add]
  congr 1
  abel

theorem wishart_split_R (β : DysonIndex) (a b c d : ℕ) (ψ : ℝ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i : Fin (β.gamma1 * d)) (j : Fin (β.gamma2 * c)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonWickWishartSupermatrix β
          (dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
            (bosonSplitCLE β a b c d (xy₀, u))) ψ).R i j).1 =
      ExteriorAlgebra.map (grassmannEmbedLeftLin (a * d + b * c) (dysonStepGrassmannRank β c d))
        ((dysonWickWishartSupermatrix β (dysonCanonicalRect β a b c d xy₀) ψ).R i j).1 +
        ((dysonStepWishartSupermatrix β (a * d + b * c) c d ψ u).R i j).1 := by
  simp only [dysonStepWishartSupermatrix_def, dysonWickWishart_R_apply, map_smul, map_add, map_sum,
    map_mul, map_neg, map_superStar_perm, map_superStar_embedLeft]
  rw [← Fintype.sum_equiv (colSplitBos β a) _ _ (fun _ ↦ rfl),
    ← Fintype.sum_equiv (colSplitFerm β b) _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [permMap_P_inl, permMap_P_inr, permMap_R_inl, permMap_R_inr,
    permMap_Q_inl, permMap_Q_inr, permMap_S_inl, permMap_S_inr]
  rw [← smul_add]
  congr 1
  abel

theorem wishart_split_S (β : DysonIndex) (a b c d : ℕ) (ψ : ℝ)
    (xy₀ : DysonRectBosonCoord β a b c d) (u : DysonStepBosonCoord β c d)
    (i j : Fin (β.gamma1 * d)) :
    ExteriorAlgebra.map (grassmannPermLin (grassmannSplitEquiv β a b c d))
        ((dysonWickWishartSupermatrix β
          (dysonCanonicalRect β (a + β.gamma1) (b + β.gamma2) c d
            (bosonSplitCLE β a b c d (xy₀, u))) ψ).S i j).1 =
      ExteriorAlgebra.map (grassmannEmbedLeftLin (a * d + b * c) (dysonStepGrassmannRank β c d))
        ((dysonWickWishartSupermatrix β (dysonCanonicalRect β a b c d xy₀) ψ).S i j).1 +
        ((dysonStepWishartSupermatrix β (a * d + b * c) c d ψ u).S i j).1 := by
  simp only [dysonStepWishartSupermatrix_def, dysonWickWishart_S_apply, map_smul, map_add, map_sum,
    map_mul, map_superStar_perm, map_superStar_embedLeft]
  rw [← Fintype.sum_equiv (colSplitBos β a) _ _ (fun _ ↦ rfl),
    ← Fintype.sum_equiv (colSplitFerm β b) _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [permMap_R_inl, permMap_R_inr, permMap_S_inl, permMap_S_inr]
  rw [← smul_add]
  congr 1
  abel

/-! ### Section 3: Left Grassmann Projection at Zero Step Coordinates -/

private lemma projLeft_stepRect_P_zero (β : DysonIndex) (K₀ c d : ℕ)
    (i : Fin (β.gamma2 * c)) (k : Fin (β.gamma2 * β.gamma1)) :
    ((dysonStepRectSupermatrix β K₀ c d 0).P i k).1 = 0 := by
  simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
    coe_evenOfScalar]
  suffices h : dysonBosonicRectBlock β c β.gamma1 0 i k = 0 by simp [h]
  rcases β.eq_cases with rfl | rfl | rfl
  · simp [dysonBosonicRectBlock_def]
  · simp [dysonBosonicRectBlock_def]
  · simp only [dysonBosonicRectBlock_def, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
      show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm i <;>
      cases ((dysonSplitEquiv DysonIndex.symplectic.gamma1).trans
        (finCongr (by simp [DysonIndex.gamma2_def]))).symm k <;> simp

private lemma projLeft_stepRect_S_zero (β : DysonIndex) (K₀ c d : ℕ)
    (i : Fin (β.gamma1 * d)) (l : Fin (β.gamma1 * β.gamma2)) :
    ((dysonStepRectSupermatrix β K₀ c d 0).S i l).1 = 0 := by
  simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
    coe_evenOfScalar]
  suffices h : dysonFermionicRectBlock β d β.gamma2 0 i l = 0 by simp [h]
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonFermionicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    cases ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm i <;>
      cases ((dysonSplitEquiv DysonIndex.orthogonal.gamma2).trans
        (finCongr (by simp [DysonIndex.gamma1_def]))).symm l <;> simp
  · simp [dysonFermionicRectBlock_def]
  · simp [dysonFermionicRectBlock_def]

private lemma projLeft_rightGen (K₀ K₁ : ℕ) (r : Fin K₁) :
    ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁)
      (grassmannGen (K₀ + K₁) (Fin.natAdd K₀ r)) = 0 := by
  have h : Fin.natAdd K₀ r = finSumFinEquiv (Sum.inr r) := rfl
  have h0 := LinearMap.congr_fun (grassmannProjLeft_comp_embedRight K₀ K₁)
    (Pi.single (Sum.inl r) (1 : ℂ))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
  rw [h, ← grassmannEmbedRight_gen K₀ K₁ r, grassmannGen_def,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, h0, map_zero]

private lemma projLeft_rightConjGen (K₀ K₁ : ℕ) (r : Fin K₁) :
    ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁)
      (grassmannConjGen (K₀ + K₁) (Fin.natAdd K₀ r)) = 0 := by
  have h : Fin.natAdd K₀ r = finSumFinEquiv (Sum.inr r) := rfl
  have h0 := LinearMap.congr_fun (grassmannProjLeft_comp_embedRight K₀ K₁)
    (Pi.single (Sum.inr r) (1 : ℂ))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
  rw [h, ← grassmannEmbedRight_conjGen K₀ K₁ r, grassmannConjGen_def,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, h0, map_zero]

private lemma projLeft_stepRect_Q (β : DysonIndex) (K₀ c d : ℕ)
    (u : DysonStepBosonCoord β c d) (i : Fin (β.gamma2 * c)) (l : Fin (β.gamma1 * β.gamma2)) :
    ExteriorAlgebra.map (grassmannProjLeftLin K₀ (dysonStepGrassmannRank β c d))
      ((dysonStepRectSupermatrix β K₀ c d u).Q i l).1 = 0 := by
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
      DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases ((dysonSplitEquiv DysonIndex.orthogonal.gamma2).trans
        (finCongr (by simp [DysonIndex.gamma1_def]))).symm l <;>
      simp [rightZetaIdx_def, projLeft_rightGen, projLeft_rightConjGen]
  · simp [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
      rightZetaIdx_def, projLeft_rightConjGen]
  · simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    cases ((dysonSplitEquiv c).trans
        (finCongr (by simp [DysonIndex.gamma2_def]))).symm i <;>
      simp [rightZetaIdx_def, projLeft_rightGen, projLeft_rightConjGen]

private lemma projLeft_stepRect_R (β : DysonIndex) (K₀ c d : ℕ)
    (u : DysonStepBosonCoord β c d) (i : Fin (β.gamma1 * d)) (k : Fin (β.gamma2 * β.gamma1)) :
    ExteriorAlgebra.map (grassmannProjLeftLin K₀ (dysonStepGrassmannRank β c d))
      ((dysonStepRectSupermatrix β K₀ c d u).R i k).1 = 0 := by
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
      DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases ((dysonSplitEquiv d).trans
        (finCongr (by simp [DysonIndex.gamma1_def]))).symm i <;>
      simp [rightChiIdx_def, projLeft_rightGen, projLeft_rightConjGen]
  · simp [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
      rightChiIdx_def, projLeft_rightConjGen]
  · simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    cases ((dysonSplitEquiv DysonIndex.symplectic.gamma1).trans
        (finCongr (by simp [DysonIndex.gamma2_def]))).symm k <;>
      simp [rightChiIdx_def, projLeft_rightGen, projLeft_rightConjGen]

theorem projLeft_stepWishart_zero (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ) :
    (∀ i j, ExteriorAlgebra.map (grassmannProjLeftLin K₀ (dysonStepGrassmannRank β c d))
        ((dysonStepWishartSupermatrix β K₀ c d ψ 0).P i j).1 = 0) ∧
    (∀ i j, ExteriorAlgebra.map (grassmannProjLeftLin K₀ (dysonStepGrassmannRank β c d))
        ((dysonStepWishartSupermatrix β K₀ c d ψ 0).Q i j).1 = 0) ∧
    (∀ i j, ExteriorAlgebra.map (grassmannProjLeftLin K₀ (dysonStepGrassmannRank β c d))
        ((dysonStepWishartSupermatrix β K₀ c d ψ 0).R i j).1 = 0) ∧
    (∀ i j, ExteriorAlgebra.map (grassmannProjLeftLin K₀ (dysonStepGrassmannRank β c d))
        ((dysonStepWishartSupermatrix β K₀ c d ψ 0).S i j).1 = 0) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp [dysonStepWishartSupermatrix_def, dysonWickWishart_P_apply, projLeft_stepRect_P_zero,
      projLeft_stepRect_Q]
  · simp [dysonStepWishartSupermatrix_def, dysonWickWishart_Q_apply, projLeft_stepRect_P_zero,
      projLeft_stepRect_Q]
  · simp [dysonStepWishartSupermatrix_def, dysonWickWishart_R_apply, projLeft_stepRect_S_zero,
      projLeft_stepRect_R]
  · simp [dysonStepWishartSupermatrix_def, dysonWickWishart_S_apply, projLeft_stepRect_S_zero,
      projLeft_stepRect_R]

end PaperLib.ProbabilityTheory

end
