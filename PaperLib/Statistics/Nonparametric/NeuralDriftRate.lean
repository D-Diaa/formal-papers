/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.NeuralDriftRisk
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticDifferentialEquation.FiniteHorizonLipschitz.Moments
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Domain-Anchored Composite Hölder Drift Rates and Admissible ReLU Architectures

This module develops domain-anchored composite Hölder classes, admissible sparse deep ReLU
architectures, and canonical Wiener non-vacuity and sharpness witnesses under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), building on
`PaperLib.Statistics.Nonparametric.NeuralDriftRisk`.

## Main declarations

* `PaperLib.ProbabilityTheory.scalarOutWidths`, `PaperLib.ProbabilityTheory.IsCompositeHolderOn`,
  `IsCompositeHolderOn.isCompositeHolder`, `IsCompositeHolderOn.mono`,
  `IsCompositeHolderOn.mono_radius`, `IsCompositeHolderOn.norm_le`, `IsCompositeHolderOn.coord`,
  `PaperLib.ProbabilityTheory.norm_le_sqrt_mul_of_forall_isCompositeHolderOn`.
* `PaperLib.ProbabilityTheory.IsAdmissibleSparseReLUArch`, `exists_isAdmissibleSparseReLUArch`,
  `IsAdmissibleSparseReLUArch.of_le_mul`, `IsAdmissibleSparseReLUArch.of_mul_sample`.
* `PaperLib.ProbabilityTheory.exists_discreteDriftError_ge_one_outside_compact`,
  `PaperLib.ProbabilityTheory.compositeHolderRate_mul_log_zero_at_n_one`,
  `PaperLib.ProbabilityTheory.exists_discreteDriftErrorOn_pos_at_n_one`.

## References

* J. Schmidt-Hieber, *Nonparametric regression using deep neural networks with ReLU activation
  function*, Annals of Statistics 48(4), 1875–1897 (2020), `doi:10.1214/19-aos1875`.
* L. Györfi, M. Kohler, A. Krzyżak, and H. Walk, *A Distribution-Free Theory of Nonparametric
  Regression*, Springer Series in Statistics, Springer-Verlag, New York, 2002,
  `doi:10.1007/b97848`.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University
  Press, 2019, `doi:10.1017/9781108627771`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset SparseReLUNetwork CompositeHolder
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Domain-Anchored Composite Hölder Classes and Coordinate Projection -/

section CompositeHolderOn

/-- Replaces the final output dimension `d (Fin.last (q + 1))` of `d : Fin (q + 2) → ℕ` by `1`. -/
@[expose] def scalarOutWidths {q : ℕ} (d : Fin (q + 2) → ℕ) (k : Fin (q + 2)) : ℕ :=
  if k = Fin.last (q + 1) then 1 else d k

@[simp, grind =] theorem scalarOutWidths_zero {q : ℕ} (d : Fin (q + 2) → ℕ) :
    scalarOutWidths d 0 = d 0 := by
  dsimp only [scalarOutWidths]; split_ifs with h; · exact absurd h Fin.last_pos.ne
  rfl

@[simp, grind =] theorem scalarOutWidths_castSucc {q : ℕ} (d : Fin (q + 2) → ℕ) (j : Fin (q + 1)) :
    scalarOutWidths d j.castSucc = d j.castSucc := by
  dsimp only [scalarOutWidths]; split_ifs with h; · exact absurd h (Fin.castSucc_lt_last j).ne
  rfl

@[simp, grind =] theorem scalarOutWidths_last {q : ℕ} (d : Fin (q + 2) → ℕ) :
    scalarOutWidths d (Fin.last (q + 1)) = 1 := by
  dsimp only [scalarOutWidths]; split_ifs with h; · rfl
  exact absurd rfl h

/-- Domain-anchored composite Hölder membership: `f` admits a `(q + 1)`-layer composite Hölder
representation whose input hyperrectangle `boxSet (d 0) (a 0) (b 0)` covers `D`. -/
def IsCompositeHolderOn (q : ℕ) (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (K_H : ℝ) (D : Set (Fin (d 0) → ℝ))
    (f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)) : Prop :=
  ∃ (a b : Fin (q + 2) → ℝ) (g : (i : Fin (q + 1)) → (Fin (d i.castSucc) → ℝ) → Fin (d i.succ) → ℝ),
    D ⊆ boxSet (d 0) (a 0) (b 0) ∧ (∀ i, a i < b i ∧ |a i| ≤ K_H ∧ |b i| ≤ K_H) ∧
    (∀ i, MapsTo (g i) (boxSet (d i.castSucc) (a i.castSucc) (b i.castSucc))
      (boxSet (d i.succ) (a i.succ) (b i.succ))) ∧
    (∀ i j, ∃ (idx : Fin (t i) → Fin (d i.castSucc)) (h : (Fin (t i) → ℝ) → ℝ),
      Function.Injective idx ∧
      IsInHolderBall (t i) (β i) K_H (boxSet (t i) (a i.castSucc) (b i.castSucc)) h ∧
      ∀ x, g i x j = h (x ∘ idx)) ∧ EqOn f (evalCompositeLayers g) (boxSet (d 0) (a 0) (b 0))

/-- Logical equivalence characterization of `PaperLib.ProbabilityTheory.IsCompositeHolderOn`. -/
@[grind =] theorem isCompositeHolderOn_iff {q : ℕ} {d : Fin (q + 2) → ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {K_H : ℝ} {D : Set (Fin (d 0) → ℝ)}
    {f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)} :
    IsCompositeHolderOn q d t β K_H D f ↔
      ∃ (a b : Fin (q + 2) → ℝ)
        (g : (i : Fin (q + 1)) → (Fin (d i.castSucc) → ℝ) → Fin (d i.succ) → ℝ),
        D ⊆ boxSet (d 0) (a 0) (b 0) ∧ (∀ i, a i < b i ∧ |a i| ≤ K_H ∧ |b i| ≤ K_H) ∧
        (∀ i, MapsTo (g i) (boxSet (d i.castSucc) (a i.castSucc) (b i.castSucc))
          (boxSet (d i.succ) (a i.succ) (b i.succ))) ∧
        (∀ i j, ∃ (idx : Fin (t i) → Fin (d i.castSucc)) (h : (Fin (t i) → ℝ) → ℝ),
          Function.Injective idx ∧
          IsInHolderBall (t i) (β i) K_H (boxSet (t i) (a i.castSucc) (b i.castSucc)) h ∧
          ∀ x, g i x j = h (x ∘ idx)) ∧
        EqOn f (evalCompositeLayers g) (boxSet (d 0) (a 0) (b 0)) := by rfl

/-- Forgetting the domain anchor embeds `IsCompositeHolderOn` into `IsCompositeHolder`. -/
theorem IsCompositeHolderOn.isCompositeHolder {q : ℕ} {d : Fin (q + 2) → ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {K_H : ℝ} {D : Set (Fin (d 0) → ℝ)}
    {f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hf : IsCompositeHolderOn q d t β K_H D f) : IsCompositeHolder q d t β K_H f := by
  obtain ⟨a, b, g, _, hab, hmaps, hcoord, heq⟩ := hf
  exact isCompositeHolder_def q d t β K_H f |>.mpr
    ⟨a, b, g, hab, hmaps, hcoord, fun x hx ↦ evalCompositeLayers_def g x ▸ heq hx⟩

/-- Domain antitonicity: `D₁ ⊆ D₂` transfers `IsCompositeHolderOn` from `D₂` to `D₁`. -/
theorem IsCompositeHolderOn.mono {q : ℕ} {d : Fin (q + 2) → ℕ} {t : Fin (q + 1) → ℕ}
    {β : Fin (q + 1) → ℝ} {K_H : ℝ} {D₁ D₂ : Set (Fin (d 0) → ℝ)}
    {f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hD : D₁ ⊆ D₂) (hf : IsCompositeHolderOn q d t β K_H D₂ f) :
    IsCompositeHolderOn q d t β K_H D₁ f := by
  obtain ⟨a, b, g, hsub, hab, hmaps, hcoord, heq⟩ := hf
  exact ⟨a, b, g, hD.trans hsub, hab, hmaps, hcoord, heq⟩

/-- Radius monotonicity: `K₁ ≤ K₂` transfers `IsCompositeHolderOn` from `K₁` to `K₂`. -/
theorem IsCompositeHolderOn.mono_radius {q : ℕ} {d : Fin (q + 2) → ℕ} {t : Fin (q + 1) → ℕ}
    {β : Fin (q + 1) → ℝ} {K₁ K₂ : ℝ} {D : Set (Fin (d 0) → ℝ)}
    {f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hK : K₁ ≤ K₂) (hf : IsCompositeHolderOn q d t β K₁ D f) :
    IsCompositeHolderOn q d t β K₂ D f := by
  obtain ⟨a, b, g, hsub, hab, hmaps, hcoord, heq⟩ := hf
  refine ⟨a, b, g, hsub, fun i ↦ ⟨(hab i).1, (hab i).2.1.trans hK, (hab i).2.2.trans hK⟩,
    hmaps, fun i j ↦ ?_, heq⟩
  obtain ⟨idx, h, hinj, hh, hgx⟩ := hcoord i j; exact ⟨idx, h, hinj, hh.mono_radius hK, hgx⟩

private lemma evalCompositeLayers_mapsTo_boxSet :
    ∀ {n : ℕ} {d : Fin (n + 1) → ℕ} {a b : Fin (n + 1) → ℝ}
      {g : (i : Fin n) → (Fin (d i.castSucc) → ℝ) → Fin (d i.succ) → ℝ},
      (∀ i, MapsTo (g i) (boxSet (d i.castSucc) (a i.castSucc) (b i.castSucc))
        (boxSet (d i.succ) (a i.succ) (b i.succ))) →
      MapsTo (evalCompositeLayers g) (boxSet (d 0) (a 0) (b 0))
        (boxSet (d (Fin.last n)) (a (Fin.last n)) (b (Fin.last n)))
  | 0, _, _, _, _, _ => fun _ hx ↦ by simpa [evalCompositeLayers_zero] using hx
  | _ + 1, d, a, b, g, hmaps => fun x hx ↦ by
      rw [evalCompositeLayers_succ]; exact evalCompositeLayers_mapsTo_boxSet (d := d ∘ Fin.succ)
        (a := a ∘ Fin.succ) (b := b ∘ Fin.succ) (fun i ↦ hmaps i.succ) (hmaps 0 hx)

/-- Pointwise supremum-norm bound `‖f x‖ ≤ K_H` on `D` under `IsCompositeHolderOn`. -/
theorem IsCompositeHolderOn.norm_le {q : ℕ} {d : Fin (q + 2) → ℕ} {t : Fin (q + 1) → ℕ}
    {β : Fin (q + 1) → ℝ} {K_H : ℝ} {D : Set (Fin (d 0) → ℝ)}
    {f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hf : IsCompositeHolderOn q d t β K_H D f) {x : Fin (d 0) → ℝ} (hx : x ∈ D) : ‖f x‖ ≤ K_H := by
  obtain ⟨a, b, g, hsub, hab, hmaps, _, heq⟩ := hf; rw [heq (hsub hx)]
  exact (norm_le_max_abs_of_mem_boxSet (evalCompositeLayers_mapsTo_boxSet hmaps (hsub hx))).trans
    (max_le (hab (Fin.last (q + 1))).2.1 (hab (Fin.last (q + 1))).2.2)

private lemma exists_coord_layers :
    ∀ (q : ℕ) (d d' : Fin (q + 2) → ℕ) (hd_zero : d' 0 = d 0)
      (_hd_cast : ∀ j : Fin (q + 1), d' j.castSucc = d j.castSucc)
      (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) (K_H : ℝ) (a b : Fin (q + 2) → ℝ)
      (g : (i : Fin (q + 1)) → (Fin (d i.castSucc) → ℝ) → Fin (d i.succ) → ℝ),
      (∀ i, MapsTo (g i) (boxSet (d i.castSucc) (a i.castSucc) (b i.castSucc))
        (boxSet (d i.succ) (a i.succ) (b i.succ))) →
      (∀ i j, ∃ (idx : Fin (t i) → Fin (d i.castSucc)) (h : (Fin (t i) → ℝ) → ℝ),
        Function.Injective idx ∧
        IsInHolderBall (t i) (β i) K_H (boxSet (t i) (a i.castSucc) (b i.castSucc)) h ∧
        ∀ x, g i x j = h (x ∘ idx)) → ∀ (i₀ : Fin (d (Fin.last (q + 1)))),
      ∃ g' : (i : Fin (q + 1)) → (Fin (d' i.castSucc) → ℝ) → Fin (d' i.succ) → ℝ,
        (∀ i, MapsTo (g' i) (boxSet (d' i.castSucc) (a i.castSucc) (b i.castSucc))
          (boxSet (d' i.succ) (a i.succ) (b i.succ))) ∧
        (∀ i j, ∃ (idx : Fin (t i) → Fin (d' i.castSucc)) (h : (Fin (t i) → ℝ) → ℝ),
          Function.Injective idx ∧
          IsInHolderBall (t i) (β i) K_H (boxSet (t i) (a i.castSucc) (b i.castSucc)) h ∧
          ∀ x, g' i x j = h (x ∘ idx)) ∧ ∀ x : Fin (d' 0) → ℝ,
          evalCompositeLayers g' x = fun _ ↦ evalCompositeLayers g (x ∘ Fin.cast hd_zero.symm) i₀
  | 0, d, d', _, hd_cast, t, β, K_H, a, b, g, hmaps, hcoord, i₀ => by
      let g₀ : (Fin (d' (0 : Fin 1).castSucc) → ℝ) → Fin (d' (0 : Fin 1).succ) → ℝ :=
        fun x _ ↦ g 0 (x ∘ Fin.cast (hd_cast 0).symm) i₀
      refine ⟨Fin.cases (motive := fun i : Fin 1 ↦
          (Fin (d' i.castSucc) → ℝ) → Fin (d' i.succ) → ℝ) g₀ finZeroElim,
        fun i x hx ↦ ?_, fun i _ ↦ ?_, fun x ↦ ?_⟩
      · rcases Fin.eq_zero i with rfl
        have hx' : x ∘ Fin.cast (hd_cast 0).symm ∈ boxSet (d 0) (a 0) (b 0) :=
          mem_boxSet_iff.mpr fun _ ↦ mem_boxSet_iff.mp hx _
        exact mem_boxSet_iff.mpr fun _ ↦ mem_boxSet_iff.mp (hmaps 0 hx') i₀
      · rcases Fin.eq_zero i with rfl; obtain ⟨idx, h, hinj, hh, hgx⟩ := hcoord 0 i₀
        exact ⟨Fin.cast (hd_cast 0).symm ∘ idx, h, (Fin.cast_injective _).comp hinj, hh,
          fun x ↦ hgx (x ∘ Fin.cast (hd_cast 0).symm)⟩
      · ext k; rw [evalCompositeLayers_succ, evalCompositeLayers_succ,
          evalCompositeLayers_zero, evalCompositeLayers_zero, Fin.cases_zero]
  | q + 1, d, d', hd_zero, hd_cast, t, β, K_H, a, b, g, hmaps, hcoord, i₀ => by
      have hd_tail : ∀ j : Fin (q + 1), (d' ∘ Fin.succ) j.castSucc = (d ∘ Fin.succ) j.castSucc :=
        fun j ↦ hd_cast j.succ
      have hd_z1 : (d' ∘ Fin.succ) 0 = (d ∘ Fin.succ) 0 := hd_tail 0
      obtain ⟨gtail, hmtail, hctail, hetail⟩ :=
        exists_coord_layers q (d ∘ Fin.succ) (d' ∘ Fin.succ) hd_z1 hd_tail (t ∘ Fin.succ)
          (β ∘ Fin.succ) K_H (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i ↦ g i.succ)
          (fun i ↦ hmaps i.succ) (fun i ↦ hcoord i.succ) i₀
      let g₀ : (Fin (d' (0 : Fin (q + 2)).castSucc) → ℝ) → Fin (d' (0 : Fin (q + 2)).succ) → ℝ :=
        fun x ↦ g 0 (x ∘ Fin.cast (hd_cast 0).symm) ∘ Fin.cast hd_z1
      have hm0 : MapsTo g₀ (boxSet (d' (0 : Fin (q + 2)).castSucc) (a 0) (b 0))
          (boxSet (d' (0 : Fin (q + 2)).succ) (a 1) (b 1)) := fun x hx ↦ by
        have hx' : x ∘ Fin.cast (hd_cast 0).symm ∈ boxSet (d 0) (a 0) (b 0) :=
          mem_boxSet_iff.mpr fun _ ↦ mem_boxSet_iff.mp hx _
        exact mem_boxSet_iff.mpr fun k ↦ mem_boxSet_iff.mp (hmaps 0 hx') (Fin.cast hd_z1 k)
      have hc0 : ∀ j : Fin (d' (0 : Fin (q + 2)).succ),
          ∃ (idx : Fin (t 0) → Fin (d' (0 : Fin (q + 2)).castSucc)) (h : (Fin (t 0) → ℝ) → ℝ),
            Function.Injective idx ∧ IsInHolderBall (t 0) (β 0) K_H (boxSet (t 0) (a 0) (b 0)) h ∧
            ∀ x, g₀ x j = h (x ∘ idx) := fun j ↦ by
        obtain ⟨idx, h, hinj, hh, hgx⟩ := hcoord 0 (Fin.cast hd_z1 j)
        exact ⟨Fin.cast (hd_cast 0).symm ∘ idx, h, (Fin.cast_injective _).comp hinj, hh,
          fun x ↦ hgx (x ∘ Fin.cast (hd_cast 0).symm)⟩
      let G := Fin.cases (motive := fun i : Fin (q + 2) ↦
          (Fin (d' i.castSucc) → ℝ) → Fin (d' i.succ) → ℝ) g₀ gtail
      refine ⟨G, fun i ↦ Fin.cases hm0 hmtail i, fun i ↦ Fin.cases hc0 hctail i, fun x ↦ ?_⟩
      have hG_succ : (fun i : Fin (q + 1) ↦ G i.succ) = gtail := funext Fin.cases_succ
      have hG_zero : G 0 x = g₀ x := congrFun Fin.cases_zero x
      have hstep : evalCompositeLayers G x =
          evalCompositeLayers (d := d' ∘ Fin.succ) gtail (g₀ x) := by
        refine (evalCompositeLayers_succ G x).trans ?_; rw [hG_succ, hG_zero]
      have hcomp : g₀ x ∘ Fin.cast hd_z1.symm = g 0 (x ∘ Fin.cast hd_zero.symm) := by
        ext j; have hj : Fin.cast hd_z1 (Fin.cast hd_z1.symm j) = j := by ext; rfl
        dsimp only [g₀, Function.comp_apply]; rw [hj]
        exact congrArg (fun z ↦ g 0 z j) (by ext; rfl)
      rw [hstep, hetail (g₀ x), hcomp]
      ext _; exact (congrFun (evalCompositeLayers_succ g (x ∘ Fin.cast hd_zero.symm)) i₀).symm

/-- Vector-to-scalar output coordinate projection into `scalarOutWidths d`. -/
theorem IsCompositeHolderOn.coord {q : ℕ} {d : Fin (q + 2) → ℕ} {t : Fin (q + 1) → ℕ}
    {β : Fin (q + 1) → ℝ} {K_H : ℝ} {D : Set (Fin (d 0) → ℝ)}
    {f : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hf : IsCompositeHolderOn q d t β K_H D f) (i₀ : Fin (d (Fin.last (q + 1)))) :
    IsCompositeHolderOn q (scalarOutWidths d) t β K_H
      ((fun y ↦ y ∘ Fin.cast (scalarOutWidths_zero d).symm) ⁻¹' D)
      (fun y _ ↦ f (y ∘ Fin.cast (scalarOutWidths_zero d).symm) i₀) := by
  obtain ⟨a, b, g, hsub, hab, hmaps, hcoord, heq⟩ := hf
  obtain ⟨g', hm', hc', he'⟩ := exists_coord_layers q d (scalarOutWidths d)
    (scalarOutWidths_zero d) (scalarOutWidths_castSucc d) t β K_H a b g hmaps hcoord i₀
  have hbox : ((fun y ↦ y ∘ Fin.cast (scalarOutWidths_zero d).symm) ⁻¹' D) ⊆
      boxSet (scalarOutWidths d 0) (a 0) (b 0) := fun y hy ↦ mem_boxSet_iff.mpr fun k ↦ by
    have hk := mem_boxSet_iff.mp (hsub hy) (Fin.cast (scalarOutWidths_zero d) k)
    have heqk : (y ∘ Fin.cast (scalarOutWidths_zero d).symm)
        (Fin.cast (scalarOutWidths_zero d) k) = y k := congrArg y (by ext; rfl)
    exact ⟨hk.1.trans_eq heqk, heqk.symm.trans_le hk.2⟩
  refine ⟨a, b, g', hbox, hab, hm', hc', fun y hy ↦ ?_⟩
  have hy' : y ∘ Fin.cast (scalarOutWidths_zero d).symm ∈ boxSet (d 0) (a 0) (b 0) :=
    mem_boxSet_iff.mpr fun _ ↦ mem_boxSet_iff.mp hy _
  dsimp only; rw [he' y, heq hy']

/-- Euclidean norm bound `‖b (WithLp.toLp 2 z)‖ ≤ √d * K_H` on `𝒦` from coordinate bounds. -/
theorem norm_le_sqrt_mul_of_forall_isCompositeHolderOn {d q : ℕ} {d_arch : Fin (q + 2) → ℕ}
    (hd0 : d_arch 0 = d) (hdL : d_arch (Fin.last (q + 1)) = 1)
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {K_H : ℝ} (hK : 0 ≤ K_H)
    {𝒦 : Set (Fin d → ℝ)} {b : Euc(d) → Euc(d)}
    (hb : ∀ i : Fin d, IsCompositeHolderOn q d_arch t β K_H
      ((fun y : Fin (d_arch 0) → ℝ ↦ y ∘ Fin.cast hd0.symm) ⁻¹' 𝒦)
      (fun y _ ↦ (b (WithLp.toLp 2 (y ∘ Fin.cast hd0.symm))).ofLp i))
    {z : Fin d → ℝ} (hz : z ∈ 𝒦) : ‖b (WithLp.toLp 2 z)‖ ≤ Real.sqrt d * K_H := by
  have hcast : ((z ∘ Fin.cast hd0) ∘ Fin.cast hd0.symm) = z := by ext k; simp
  have hz' : (z ∘ Fin.cast hd0) ∈ (fun y : Fin (d_arch 0) → ℝ ↦ y ∘ Fin.cast hd0.symm) ⁻¹' 𝒦 := by
    simpa [Set.mem_preimage, hcast] using hz
  have hcoord_le (i : Fin d) : |(b (WithLp.toLp 2 z)).ofLp i| ≤ K_H := by
    have h2 := (norm_le_pi_norm (fun _ : Fin (d_arch (Fin.last (q + 1))) ↦
      (b (WithLp.toLp 2 ((z ∘ Fin.cast hd0) ∘ Fin.cast hd0.symm))).ofLp i)
      ⟨0, by omega⟩).trans ((hb i).norm_le hz')
    simpa [Real.norm_eq_abs, hcast] using h2
  have hsq : ‖b (WithLp.toLp 2 z)‖ ^ 2 ≤ (Real.sqrt d * K_H) ^ 2 := by
    rw [euclideanSpace_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ((b (WithLp.toLp 2 z)).ofLp i) ^ 2
        ≤ ∑ _i : Fin d, K_H ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_le i) 2
      _ = (d : ℝ) * K_H ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hK)

end CompositeHolderOn

/-! ### 2. Admissible Sparse ReLU Architectures and Sample-Size Transfer -/

section AdmissibleArch

/-- Admissible sparse ReLU network architecture at sample size `n` for `(q, t, β)`. -/
def IsAdmissibleSparseReLUArch (n q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ)
    (c_L C_L c_p c_s C_s : ℝ) (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) : Prop :=
  1 ≤ L ∧ 2 ≤ s ∧ c_L * Real.logb 2 (n : ℝ) ≤ (L : ℝ) ∧ (L : ℝ) ≤ C_L * Real.logb 2 (n : ℝ) ∧
  (∀ j : Fin L, c_p * ((n : ℝ) * compositeHolderRate n q t β) ≤ (p j.succ.castSucc : ℝ)) ∧
  c_s * ((n : ℝ) * compositeHolderRate n q t β * Real.log (n : ℝ)) ≤ (s : ℝ) ∧
  (s : ℝ) ≤ C_s * ((n : ℝ) * compositeHolderRate n q t β * Real.log (n : ℝ))

/-- Logical equivalence characterization of
`PaperLib.ProbabilityTheory.IsAdmissibleSparseReLUArch`. -/
@[grind =] theorem isAdmissibleSparseReLUArch_iff {n q : ℕ} {t : Fin (q + 1) → ℕ}
    {β : Fin (q + 1) → ℝ} {c_L C_L c_p c_s C_s : ℝ} {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} :
    IsAdmissibleSparseReLUArch n q t β c_L C_L c_p c_s C_s L p s ↔
      1 ≤ L ∧ 2 ≤ s ∧ c_L * Real.logb 2 (n : ℝ) ≤ (L : ℝ) ∧
      (L : ℝ) ≤ C_L * Real.logb 2 (n : ℝ) ∧
      (∀ j : Fin L, c_p * ((n : ℝ) * compositeHolderRate n q t β) ≤ (p j.succ.castSucc : ℝ)) ∧
      c_s * ((n : ℝ) * compositeHolderRate n q t β * Real.log (n : ℝ)) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ C_s * ((n : ℝ) * compositeHolderRate n q t β * Real.log (n : ℝ)) := by rfl

private lemma one_le_mul_compositeHolderRate {n q : ℕ} (hn : 1 ≤ n)
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} (hβ : ∀ i, 0 < β i) :
    1 ≤ (n : ℝ) * compositeHolderRate n q t β := by
  have h1 : compositeHolderRate 1 q t β = 1 := by rw [compositeHolderRate_def]; simp
  simpa [h1] using mul_compositeHolderRate_mono (t := t) hβ le_rfl hn

/-- **Constructive existence of admissible sparse ReLU architectures** for all `n ≥ 2`. -/
theorem exists_isAdmissibleSparseReLUArch {n q : ℕ} (hn : 2 ≤ n)
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} (hβ : ∀ i, 0 < β i)
    {c_L C_L c_p c_s C_s : ℝ} (hCL : max 1 (c_L + 1) ≤ C_L)
    (hcs : 0 ≤ c_s) (hCs : c_s + 2 / Real.log 2 ≤ C_s) (d_in d_out : ℕ) :
    ∃ (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ), p 0 = d_in ∧ p (Fin.last (L + 1)) = d_out ∧
      IsAdmissibleSparseReLUArch n q t β c_L C_L c_p c_s C_s L p s := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_ge_one : 1 ≤ Real.logb 2 (n : ℝ) :=
    (Real.logb_self_eq_one (by norm_num)).symm.trans_le
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (Nat.ofNat_le_cast.mpr hn))
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hn)
  have hnφ_ge := one_le_mul_compositeHolderRate (t := t) (by omega : 1 ≤ n) hβ
  let A : ℝ := (n : ℝ) * compositeHolderRate n q t β * Real.log (n : ℝ)
  have hA_ge : Real.log 2 ≤ A := by
    simpa using mul_le_mul hnφ_ge hlog_ge hlog2_pos.le (by linarith)
  have hA_pos : 0 < A := hlog2_pos.trans_le hA_ge
  let L : ℕ := max 1 ⌈c_L * Real.logb 2 (n : ℝ)⌉₊
  let w : ℕ := ⌈c_p * ((n : ℝ) * compositeHolderRate n q t β)⌉₊
  let p : Fin (L + 2) → ℕ := fun k ↦
    if k = 0 then d_in else if k = Fin.last (L + 1) then d_out else w
  let s : ℕ := max 2 ⌈c_s * A⌉₊
  refine ⟨L, p, s, by simp [p], by simp [p, Fin.last_pos.ne'], ?_⟩
  rw [isAdmissibleSparseReLUArch_iff]
  refine ⟨le_max_left 1 _, le_max_left 2 _,
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)), ?_, fun j ↦ ?_,
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _)), ?_⟩
  · rcases le_or_gt ⌈c_L * Real.logb 2 (n : ℝ)⌉₊ 1 with hL1 | hL1
    · rw [show L = 1 from max_eq_left hL1, Nat.cast_one]
      exact (by linarith : (1 : ℝ) ≤ 1 * Real.logb 2 (n : ℝ)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hCL) (by linarith))
    · have hpos : 0 < c_L * Real.logb 2 (n : ℝ) := Nat.ceil_pos.mp (zero_lt_one.trans hL1)
      rw [show L = ⌈c_L * Real.logb 2 (n : ℝ)⌉₊ from max_eq_right hL1.le]
      exact (by linarith [Nat.ceil_lt_add_one hpos.le] :
        (⌈c_L * Real.logb 2 (n : ℝ)⌉₊ : ℝ) ≤ (c_L + 1) * Real.logb 2 (n : ℝ)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hCL) (by linarith))
  · have hj0 : j.succ.castSucc ≠ (0 : Fin (L + 2)) := fun h ↦ by
      have hv : j.1 + 1 = 0 := congrArg Fin.val h; omega
    have hjL : j.succ.castSucc ≠ Fin.last (L + 1) := (Fin.castSucc_lt_last j.succ).ne
    have hpj : p j.succ.castSucc = w := by
      dsimp only [p]; split_ifs <;> first | contradiction | rfl
    rw [hpj]; exact Nat.le_ceil _
  · have h2_le : 2 ≤ (2 / Real.log 2) * A := (div_mul_cancel₀ (2 : ℝ) hlog2_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hA_ge (by positivity))
    rcases le_or_gt ⌈c_s * A⌉₊ 2 with hs2 | hs2
    · rw [show s = 2 from max_eq_left hs2, Nat.cast_ofNat]
      exact h2_le.trans ((mul_le_mul_of_nonneg_right (by linarith) hA_pos.le).trans
        (mul_le_mul_of_nonneg_right hCs hA_pos.le))
    · have hpos : 0 < c_s * A := Nat.ceil_pos.mp (by omega)
      rw [show s = ⌈c_s * A⌉₊ from max_eq_right hs2.le]
      exact (by linarith [Nat.ceil_lt_add_one hpos.le] :
        (⌈c_s * A⌉₊ : ℝ) ≤ (c_s + 2 / Real.log 2) * A).trans
        (mul_le_mul_of_nonneg_right hCs hA_pos.le)

/-- **Subsample transfer of sparse ReLU architecture admissibility** from `N ≤ K * n` to `n`. -/
theorem IsAdmissibleSparseReLUArch.of_le_mul {n N q : ℕ} {K : ℝ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} (hβ : ∀ i, 0 < β i)
    (hn : 2 ≤ n) (hN : n ≤ N) (hK : 1 ≤ K) (hle : (N : ℝ) ≤ K * (n : ℝ))
    {c_L C_L c_p c_s C_s : ℝ} (hcL : 0 ≤ c_L) (hCL : 0 ≤ C_L)
    (hcp : 0 ≤ c_p) (hcs : 0 ≤ c_s) (hCs : 0 ≤ C_s) {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ}
    (harch : IsAdmissibleSparseReLUArch N q t β c_L C_L c_p c_s C_s L p s) :
    IsAdmissibleSparseReLUArch n q t β
      c_L (C_L * (1 + Real.logb 2 K)) c_p c_s (C_s * (K * (1 + Real.logb 2 K))) L p s := by
  obtain ⟨hL1, hs2, hL_lo, hL_hi, hp_lo, hs_lo, hs_hi⟩ := harch
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n_pos : 0 < Real.log (n : ℝ) :=
    hlog2_pos.trans_le (Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hn))
  have hlog_mono : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hn_pos (Nat.cast_le.mpr hN)
  have hlogb_mono :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos (Nat.cast_le.mpr hN)
  have hlog_hi := log_le_mul_log_of_le_mul (by omega) hn hK hle
  have hlogb_hi : Real.logb 2 (N : ℝ) ≤ (1 + Real.logb 2 K) * Real.logb 2 (n : ℝ) :=
    (div_le_div_of_nonneg_right hlog_hi hlog2_pos.le).trans_eq (mul_div_assoc _ _ _)
  have hnφ_mono := mul_compositeHolderRate_mono (t := t) hβ (by omega) hN
  have hφ_anti := compositeHolderRate_antitone (t := t) hβ (by omega) hN
  have hφ_nn : 0 ≤ compositeHolderRate n q t β := (compositeHolderRate_pos (by omega) q t β).le
  have hφN_nn : 0 ≤ compositeHolderRate N q t β := (compositeHolderRate_pos (by omega) q t β).le
  have hKn : 0 ≤ K * (n : ℝ) := mul_nonneg (zero_le_one.trans hK) (Nat.cast_nonneg n)
  have hNφ_hi : (N : ℝ) * compositeHolderRate N q t β ≤
      K * ((n : ℝ) * compositeHolderRate n q t β) :=
    (mul_le_mul hle hφ_anti hφN_nn hKn).trans_eq (mul_assoc _ _ _)
  refine ⟨hL1, hs2, (mul_le_mul_of_nonneg_left hlogb_mono hcL).trans hL_lo,
    hL_hi.trans ((mul_le_mul_of_nonneg_left hlogb_hi hCL).trans_eq (mul_assoc _ _ _).symm),
    fun j ↦ (mul_le_mul_of_nonneg_left hnφ_mono hcp).trans (hp_lo j), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul hnφ_mono hlog_mono hlog_n_pos.le
      (mul_nonneg (Nat.cast_nonneg N) hφN_nn)) hcs).trans hs_lo
  · have hprod_hi := (mul_le_mul hNφ_hi hlog_hi (hlog_n_pos.le.trans hlog_mono)
      (mul_nonneg (zero_le_one.trans hK) (mul_nonneg (Nat.cast_nonneg n) hφ_nn))).trans_eq
      (by ring : K * ((n : ℝ) * compositeHolderRate n q t β) *
        ((1 + Real.logb 2 K) * Real.log (n : ℝ)) =
        (K * (1 + Real.logb 2 K)) * ((n : ℝ) * compositeHolderRate n q t β * Real.log (n : ℝ)))
    exact hs_hi.trans ((mul_le_mul_of_nonneg_left hprod_hi hCs).trans_eq (mul_assoc _ _ _).symm)

/-- Exact integer-multiple specialization of `IsAdmissibleSparseReLUArch.of_le_mul`. -/
theorem IsAdmissibleSparseReLUArch.of_mul_sample {n K q : ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} (hβ : ∀ i, 0 < β i) (hn : 2 ≤ n) (hK : 1 ≤ K)
    {c_L C_L c_p c_s C_s : ℝ} (hcL : 0 ≤ c_L) (hCL : 0 ≤ C_L)
    (hcp : 0 ≤ c_p) (hcs : 0 ≤ c_s) (hCs : 0 ≤ C_s) {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ}
    (harch : IsAdmissibleSparseReLUArch (K * n) q t β c_L C_L c_p c_s C_s L p s) :
    IsAdmissibleSparseReLUArch n q t β c_L (C_L * (1 + Real.logb 2 (K : ℝ))) c_p c_s
      (C_s * ((K : ℝ) * (1 + Real.logb 2 (K : ℝ)))) L p s :=
  harch.of_le_mul hβ hn (Nat.le_mul_of_pos_left n hK)
    (Nat.one_le_cast.mpr hK) (by push_cast; exact le_rfl) hcL hCL hcp hcs hCs

end AdmissibleArch

/-! ### 3. Canonical Wiener Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev WienerPath2 := Fin 2 → ℕ → C(unitInterval, ℝ)

private def witnessCompWidths : Fin 2 → ℕ | ⟨0, _⟩ => 2 | _ => 1

private lemma hd0_wit : witnessCompWidths 0 = 2 := rfl

private lemma hdL_wit : witnessCompWidths (Fin.last 1) = 1 := rfl

private def witnessNetWidths : Fin 3 → ℕ | ⟨0, _⟩ => 2 | _ => 1

private lemma hp0_wit : witnessNetWidths 0 = 2 := rfl

private lemma hpL_wit : witnessNetWidths (Fin.last 2) = 1 := rfl

private def witnessDriftVec : Euc(2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 / 16 else -(1 / 32))

private def witnessDrift (_ : Euc(2)) : Euc(2) := witnessDriftVec

private def witnessDiff (_ : Euc(2)) : Matrix (Fin 2) (Fin 2) ℝ := 1

private lemma isMultidimLipschitzCoeff_witness :
    IsMultidimLipschitzCoeff witnessDrift witnessDiff 1 := by
  rw [isMultidimLipschitzCoeff_iff]; refine ⟨zero_le_one, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · simp only [witnessDrift, sub_self, norm_zero]; positivity
  · simp only [witnessDiff, sub_self, sdeFrobeniusSq_zero]; positivity

private lemma isCompositeHolderOn_const_coord {c₀ : ℝ} (hc₀ : |c₀| ≤ 1 / 16) :
    IsCompositeHolderOn 0 witnessCompWidths (fun _ ↦ 1) (fun _ ↦ 2) 1 (boxSet 2 (-1) 1)
      (fun _ _ ↦ c₀) := by
  have hball : IsInHolderBall 1 2 1 (boxSet 1 (-1) 1) (fun _ : Fin 1 → ℝ ↦ c₀) :=
    (isInHolderBall_two_of_bounds (M₀ := 1 / 16) (M₁ := 0) (L₁ := 0)
      (uniqueDiffOn_boxSet 1 (by norm_num : (-1 : ℝ) < 1)) contDiff_const (by norm_num) le_rfl
      (fun _ _ ↦ hc₀) (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)).mono_radius (by norm_num)
  refine ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ _ _ ↦ c₀, Subset.rfl,
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩, fun i _ _ ↦ ?_, fun i _ ↦ ?_, fun _ _ ↦ ?_⟩
  · rcases Fin.eq_zero i with rfl; rw [mem_boxSet_iff]; intro _; rw [abs_le] at hc₀
    exact ⟨by linarith, by linarith⟩
  · rcases Fin.eq_zero i with rfl
    exact ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ c₀, Function.injective_of_subsingleton _, hball,
      fun _ ↦ rfl⟩
  · ext k; rw [evalCompositeLayers_succ, evalCompositeLayers_zero]

private lemma isCompositeHolderOn_witnessDrift (i : Fin 2) :
    IsCompositeHolderOn 0 witnessCompWidths (fun _ ↦ 1) (fun _ ↦ 2) 1
      ((fun y : Fin (witnessCompWidths 0) → ℝ ↦ y ∘ Fin.cast hd0_wit.symm) ⁻¹' boxSet 2 (-1) 1)
      (fun y _ ↦ (witnessDrift (WithLp.toLp 2 (y ∘ Fin.cast hd0_wit.symm))).ofLp i) := by
  refine (isCompositeHolderOn_const_coord (c₀ := witnessDriftVec.ofLp i) ?_).mono fun _ hy ↦ hy
  fin_cases i <;> simp [witnessDriftVec]; norm_num

private def prodWienerMeasure (m : ℕ) : Measure (Fin m → WienerPath2) :=
  Measure.pi fun _ : Fin m ↦ piGluedWienerMeasure (Fin 2)

private def prodWienerBrownian {m : ℕ} (k : Fin m) (i : Fin 2) (t : ℝ≥0)
    (ω : Fin m → WienerPath2) : ℝ := piGluedWienerProcess (Fin 2) i t (ω k)

private lemma prodWienerBrownian_meas {m : ℕ} (k : Fin m) (t : ℝ≥0) :
    StronglyMeasurable fun (ω : Fin m → WienerPath2) (i : Fin 2) ↦ prodWienerBrownian k i t ω :=
  (Measurable.of_eval fun i ↦ (measurable_gluedWienerProcess t).comp
    ((measurable_pi_apply i).comp (measurable_pi_apply k))).stronglyMeasurable

private def prodWienerFiltration {m : ℕ} (k : Fin m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin m → WienerPath2)) :=
  Filtration.natural (fun u ω i ↦ prodWienerBrownian k i u ω) (prodWienerBrownian_meas k)

private lemma isFilteredIndepPreBrownian_prodWiener {m : ℕ} (k : Fin m) :
    IsFilteredIndepPreBrownian (prodWienerFiltration k) (prodWienerBrownian k)
      (prodWienerMeasure m) := by
  have hmp : MeasurePreserving (Function.eval k) (prodWienerMeasure m)
      (piGluedWienerMeasure (Fin 2)) := measurePreserving_eval _ k
  have hbase := isIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hindep : IsIndepPreBrownian (prodWienerBrownian k) (prodWienerMeasure m) := by
    refine ⟨by unfold prodWienerMeasure; infer_instance,
      fun i ↦ ⟨fun I ↦ ((hbase.2.1 i).hasLaw I).comp hmp.hasLaw⟩, ?_⟩
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hf_meas (i : Fin 2) : Measurable (fun ω₀ : WienerPath2 ↦
        fun t : ℝ≥0 ↦ piGluedWienerProcess (Fin 2) i t ω₀) :=
      Measurable.of_eval fun t ↦ (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)
    have hpre (i : Fin 2) : ((fun ω t ↦ prodWienerBrownian k i t ω) ⁻¹' sets i) =
        Function.eval k ⁻¹' ((fun ω₀ t ↦ piGluedWienerProcess (Fin 2) i t ω₀) ⁻¹' sets i) := rfl
    let E : Set WienerPath2 := ⋂ i ∈ S, (fun ω₀ t ↦ piGluedWienerProcess (Fin 2) i t ω₀) ⁻¹' sets i
    have hinter : (⋂ i ∈ S, (fun ω t ↦ prodWienerBrownian k i t ω) ⁻¹' sets i) =
        Function.eval k ⁻¹' E := by ext ω; simp [E, hpre]
    have hE : MeasurableSet E :=
      Finset.measurableSet_biInter S fun i hi ↦ (hsets i hi).preimage (hf_meas i)
    rw [hinter, hmp.measure_preimage hE.nullMeasurableSet,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hbase.2.2 S hsets]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hpre i, hmp.measure_preimage (((hsets i hi).preimage (hf_meas i)).nullMeasurableSet)]
  exact hindep.isFilteredIndepPreBrownian_natural (prodWienerBrownian_meas k)

private def prodDriftedPath {m : ℕ} (k : Fin m) (t : ℝ≥0) (ω : Fin m → WienerPath2) : Euc(2) :=
  (t : ℝ) • witnessDriftVec + WithLp.toLp 2 (fun i : Fin 2 ↦ prodWienerBrownian k i t ω)

private lemma measurable_prodDriftedPath {m : ℕ} (k : Fin m) (t : ℝ≥0) :
    Measurable (prodDriftedPath k t) :=
  measurable_const.add ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ (measurable_gluedWienerProcess t).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply k))))

private lemma solvesMultidimItoSDE_prodDriftedPath {m : ℕ} (k : Fin m) (T : ℝ≥0) :
    SolvesMultidimItoSDE (isFilteredIndepPreBrownian_prodWiener k) T (fun _ ↦ 0) witnessDrift
      witnessDiff (prodDriftedPath k) := by
  let hB := isFilteredIndepPreBrownian_prodWiener k; have := hB.isProbabilityMeasure
  have hB_cont (j : Fin 2) : ∀ᵐ ω ∂(prodWienerMeasure m),
      Continuous (fun t ↦ prodWienerBrownian k j t ω) :=
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω k j)
  rw [solvesMultidimItoSDE_iff]
  refine ⟨fun t ↦ stronglyMeasurable_const.add ((PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
      (Filtration.stronglyAdapted_natural (prodWienerBrownian_meas k) t)),
    .of_forall fun ω ↦ (continuous_subtype_val.smul continuous_const).add
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ continuous_gluedWienerProcess (ω k i))),
    fun _ ↦ .of_forall fun _ ↦
      (continuousOn_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self,
    fun i j ↦ (TauCeti.locallyBrownianIntegrable_const_iff (P := prodWienerMeasure m)).mpr
      stronglyMeasurable_const, fun t _ i ↦ ?_⟩
  have h1 := ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_one_indist
    (hB_cont i)).ae_eq_eval t
  have hsum : (fun ω ↦ multiLocalItoIntegral hB
      (fun j s ω' ↦ witnessDiff (prodDriftedPath k s ω') i j) t ω) =ᵐ[prodWienerMeasure m]
      fun ω ↦ prodWienerBrownian k i t ω := by
    fin_cases i
    · have h0 := ((hB.coord_isFilteredPreBrownianReal 1).localItoIntegral_zero_indist
        (hB_cont 1)).ae_eq_eval t
      filter_upwards [h1, h0] with ω hω1 hω0; rw [multiLocalItoIntegral_apply, Fin.sum_univ_two]
      change (hB.coord_isFilteredPreBrownianReal 0).localItoIntegral 1 t ω +
        (hB.coord_isFilteredPreBrownianReal 1).localItoIntegral 0 t ω = _; rw [hω1, hω0]; simp
    · have h0 := ((hB.coord_isFilteredPreBrownianReal 0).localItoIntegral_zero_indist
        (hB_cont 0)).ae_eq_eval t
      filter_upwards [h0, h1] with ω hω0 hω1; rw [multiLocalItoIntegral_apply, Fin.sum_univ_two]
      change (hB.coord_isFilteredPreBrownianReal 0).localItoIntegral 0 t ω +
        (hB.coord_isFilteredPreBrownianReal 1).localItoIntegral 1 t ω = _; rw [hω0, hω1]; simp
  filter_upwards [hsum] with ω hω
  have hlhs : (prodDriftedPath k t ω).ofLp i =
      (t : ℝ) * witnessDriftVec.ofLp i + prodWienerBrownian k i t ω := rfl
  have hint_eq : (∫ s in (0 : ℝ)..(t : ℝ),
      (witnessDrift (prodDriftedPath k s.toNNReal ω)).ofLp i) =
      (t : ℝ) * witnessDriftVec.ofLp i := by simp [witnessDrift]
  rw [hlhs, hω, hint_eq, WithLp.ofLp_zero, Pi.zero_apply, zero_add]

private def clampUnit (u : ℝ) : ℝ := max (-1) (min 1 u)

private lemma abs_clampUnit_le_one (u : ℝ) : |clampUnit u| ≤ 1 := by
  rw [clampUnit, abs_le]; exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 u)⟩

private lemma sq_sub_clampUnit_le (u y : ℝ) (hy : |y| ≤ 1) :
    (u - clampUnit u) ^ 2 ≤ (u - y) ^ 2 := by
  rw [abs_le] at hy; rw [← sq_abs (u - clampUnit u), ← sq_abs (u - y)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2; unfold clampUnit
  rcases lt_trichotomy u (-1) with hu | rfl | hu
  · rw [min_eq_right (by linarith), max_eq_left hu.le,
      abs_of_neg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · simp
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [min_eq_right hu1, max_eq_right hu.le, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hu1.le, max_eq_right (by norm_num),
        abs_of_pos (by linarith), abs_of_nonneg (by linarith)]; linarith

private def constShiftVec : (j : Fin 1) → Fin (witnessNetWidths j.succ.castSucc) → ℝ
  | ⟨0, _⟩ => fun _ ↦ -1

private def constBiasNet (c : ℝ) : ReLUNetworkParams 1 witnessNetWidths where
  weightMat | ⟨0, _⟩ => 0 | ⟨1, _⟩ => Matrix.of fun _ _ ↦ c
  shiftVec := constShiftVec

private lemma constBiasNet_evalNet (c : ℝ) (x : Fin (witnessNetWidths 0) → ℝ) :
    (constBiasNet c).evalNet x = fun _ ↦ c := by
  ext ⟨k, hk⟩; have hk0 : k = 0 := by change k < 1 at hk; omega
  subst hk0
  rw [ReLUNetworkParams.evalNet_eq_evalLayer_last, show Fin.last 1 = (0 : Fin 1).succ from rfl,
    ReLUNetworkParams.evalLayer_succ, Fin.castSucc_zero, ReLUNetworkParams.evalLayer_zero]
  have hz : ((constBiasNet c).weightMat 0).mulVec x = 0 := Matrix.zero_mulVec x
  have hs : shiftedReluVec ((constBiasNet c).shiftVec 0) 0 = fun _ ↦ 1 := by
    ext r; rw [shiftedReluVec_apply]; change Real.relu (0 - -1) = 1
    rw [Real.relu_def]; norm_num
  rw [hz, hs]
  change ((Matrix.of fun _ _ ↦ c) : Matrix (Fin 1) (Fin 1) ℝ).mulVec (fun _ ↦ 1) 0 = c
  simp [Matrix.mulVec, dotProduct]

private lemma constBiasNet_mem_sparseReLUParams {c : ℝ} (hc : |c| ≤ 1) :
    constBiasNet c ∈ sparseReLUParams 1 witnessNetWidths 2 1 := by
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [ReLUNetworkParams.maxEntryNorm_le_iff _ zero_le_one]
    exact ⟨Fin.forall_fin_two.mpr ⟨fun _ _ ↦ by change |(0 : ℝ)| ≤ 1; norm_num,
      fun _ _ ↦ by change |c| ≤ 1; exact hc⟩,
      Fin.forall_fin_one.mpr fun _ ↦ by change |(-1 : ℝ)| ≤ 1; norm_num⟩
  · classical
    rw [ReLUNetworkParams.sparsity_def, Fin.sum_univ_two, Fin.sum_univ_one]
    have hc0 : (Finset.univ.filter (fun rc : Fin 1 × Fin 2 ↦
        (constBiasNet c).weightMat 0 rc.1 rc.2 ≠ 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro ⟨_, _⟩ _ hne; exact hne rfl
    have hc1 : (Finset.univ.filter (fun rc : Fin 1 × Fin 1 ↦
        (constBiasNet c).weightMat 1 rc.1 rc.2 ≠ 0)).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    have hc2 : (Finset.univ.filter (fun r : Fin 1 ↦
        (constBiasNet c).shiftVec 0 r ≠ 0)).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    change (Finset.univ.filter (fun rc : Fin 1 × Fin 2 ↦
        (constBiasNet c).weightMat 0 rc.1 rc.2 ≠ 0)).card +
      (Finset.univ.filter (fun rc : Fin 1 × Fin 1 ↦
        (constBiasNet c).weightMat 1 rc.1 rc.2 ≠ 0)).card +
      (Finset.univ.filter (fun r : Fin 1 ↦ (constBiasNet c).shiftVec 0 r ≠ 0)).card ≤ 2; omega
  · rw [constBiasNet_evalNet, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; simpa [Real.norm_eq_abs] using hc

private def clampedSampleMeanEst (n : ℕ) (i : Fin 2)
    (d_tr : Fin n → Fin 2 → Euc(2)) : ReLUNetworkParams 1 witnessNetWidths :=
  constBiasNet (clampUnit ((n : ℝ)⁻¹ * ∑ r : Fin n, ((d_tr r 1).ofLp i - (d_tr r 0).ofLp i)))

private lemma measurable_flatten_clampedSampleMeanEst (n : ℕ) (i : Fin 2) :
    Measurable (fun d_tr ↦ ReLUNetworkParams.flattenEquiv 1 witnessNetWidths
      (clampedSampleMeanEst n i d_tr)) := by
  have hsum : Continuous (fun d_tr : Fin n → Fin 2 → Euc(2) ↦
      ∑ r : Fin n, ((d_tr r 1).ofLp i - (d_tr r 0).ofLp i)) := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert r s hr ih =>
        simp_rw [Finset.sum_insert hr]
        have hr_cont : Continuous fun d_tr : Fin n → Fin 2 → Euc(2) ↦ d_tr r := continuous_apply r
        have h1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
          ((continuous_apply (1 : Fin 2)).comp hr_cont)
        have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
          ((continuous_apply (0 : Fin 2)).comp hr_cont)
        exact (h1.sub h0).add ih
  have hu : Continuous (fun d_tr : Fin n → Fin 2 → Euc(2) ↦
      clampUnit ((n : ℝ)⁻¹ * ∑ r : Fin n, ((d_tr r 1).ofLp i - (d_tr r 0).ofLp i))) :=
    continuous_const.max (continuous_const.min (continuous_const.mul hsum))
  refine (Continuous.prodMk ?_
    (continuous_const : Continuous fun _ : Fin n → Fin 2 → Euc(2) ↦ constShiftVec)).measurable
  refine continuous_pi fun ⟨j, hj⟩ ↦ continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_
  rcases j with _ | _ | j; · exact continuous_const
  · exact hu
  · omega

private lemma sum_sq_sub_mean_add {n : ℕ} (hn : 1 ≤ n) (Y : Fin n → ℝ) (y : ℝ) :
    (n : ℝ)⁻¹ * ∑ r : Fin n, (Y r - y) ^ 2 =
      ((n : ℝ)⁻¹ * ∑ r : Fin n, (Y r - ((n : ℝ)⁻¹ * ∑ k : Fin n, Y k)) ^ 2) +
        (((n : ℝ)⁻¹ * ∑ k : Fin n, Y k) - y) ^ 2 := by
  set u : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, Y k
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_sub : ∑ r : Fin n, (Y r - u) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; simp [u, mul_inv_cancel_left₀ hn0]
  have hexp : ∀ r : Fin n, (Y r - y) ^ 2 =
      (Y r - u) ^ 2 + 2 * (u - y) * (Y r - u) + (u - y) ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sub, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
    inv_mul_cancel_left₀ hn0]

private lemma driftOptGap_clampedSampleMeanEst_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    driftOptGap (prodWienerMeasure (n + 1)) 1 1 n (fun r ↦ prodDriftedPath r.castSucc) 2 1
      (boxSet 2 (-1) 1) hp0_wit hpL_wit (fun ω i ↦ clampedSampleMeanEst n i
        (fun r m ↦ prodDriftedPath r.castSucc (uniformGridTime 1 1 m.1) ω)) = 0 := by
  have h0_mem : (0 : Fin 2 → ℝ) ∈ boxSet 2 (-1) 1 := by rw [mem_boxSet_iff]; intro _; norm_num
  have hX0 (r : Fin n) (ω : Fin (n + 1) → WienerPath2) : prodDriftedPath r.castSucc 0 ω = 0 := by
    ext i; simp [prodDriftedPath, prodWienerBrownian, gluedWienerProcess_zero]
  have hcoord (i : Fin 2) : driftOptGapCoord (prodWienerMeasure (n + 1)) 1 1 n
      (fun r ↦ prodDriftedPath r.castSucc) i 2 1 (boxSet 2 (-1) 1) hp0_wit hpL_wit
      (fun ω ↦ clampedSampleMeanEst n i
        (fun r m ↦ prodDriftedPath r.castSucc (uniformGridTime 1 1 m.1) ω)) = 0 := by
    rw [driftOptGapCoord_def]; refine integral_eq_zero_of_ae (.of_forall fun ω ↦ sub_eq_zero.mpr ?_)
    refine le_antisymm ?_ (infDriftEmpiricalLoss_le _ _ _ _ _ _ _ _ _ _
      (constBiasNet_mem_sparseReLUParams (abs_clampUnit_le_one _)))
    have : Nonempty (sparseReLUParams 1 witnessNetWidths 2 1) :=
      ⟨⟨0, zero_mem_sparseReLUParams zero_le_one⟩⟩
    rw [infDriftEmpiricalLoss_def]; refine le_ciInf fun ⟨θ, hθ⟩ ↦ ?_
    let z0 : Fin (witnessNetWidths 0) → ℝ := 0
    let k0 : Fin (witnessNetWidths (Fin.last 2)) := ⟨0, by decide⟩
    let Y : Fin n → ℝ :=
      fun r ↦ driftTargetIncrement 1 1 (fun t ↦ prodDriftedPath r.castSucc t ω) i 0
    have hY_eq (r : Fin n) : Y r =
        (prodDriftedPath r.castSucc 1 ω).ofLp i - (prodDriftedPath r.castSucc 0 ω).ofLp i := by
      simp [Y, driftTargetIncrement_apply, uniformGridTime_apply, uniformGridStep_apply]
    have hloss (θ' : ReLUNetworkParams 1 witnessNetWidths) :
        driftEmpiricalLossParam 1 1 n (fun r t ↦ prodDriftedPath r.castSucc t ω) i
          (boxSet 2 (-1) 1) hp0_wit hpL_wit θ' =
          (n : ℝ)⁻¹ * ∑ r : Fin n, (Y r - θ'.evalNet z0 k0) ^ 2 := by
      rw [driftEmpiricalLossParam_apply, driftEmpiricalLoss_apply]
      simp only [Nat.cast_one, mul_one, Finset.range_one, Finset.sum_singleton,
        uniformGridTime_zero]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hX0 r ω, WithLp.ofLp_zero, indicator_of_mem h0_mem]; rfl
    rw [hloss, hloss]
    have hev_est : (clampedSampleMeanEst n i
        (fun r m ↦ prodDriftedPath r.castSucc (uniformGridTime 1 1 m.1) ω)).evalNet z0 k0 =
        clampUnit ((n : ℝ)⁻¹ * ∑ r : Fin n, Y r) := by
      simp only [clampedSampleMeanEst, constBiasNet_evalNet]; congr 2
      exact Finset.sum_congr rfl fun r _ ↦ by simp [hY_eq r, uniformGridTime_apply]
    have hy_bd : |θ.evalNet z0 k0| ≤ 1 := by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (θ.evalNet z0) k0).trans (hθ.2.2 z0)
    rw [hev_est, sum_sq_sub_mean_add hn Y (clampUnit ((n : ℝ)⁻¹ * ∑ r : Fin n, Y r)),
      sum_sq_sub_mean_add hn Y (θ.evalNet z0 k0)]
    exact add_le_add le_rfl (sq_sub_clampUnit_le _ _ hy_bd)
  rw [driftOptGap_def]; simp_rw [hcoord]; exact ciSup_const

/- Unconditional 2-dimensional Wiener diffusion witness inhabiting the SDE, composite Hölder,
i.i.d. path, Borel-measurable estimator, and exact `driftOptGap = 0` hypotheses. -/
example :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (d_arch : Fin 2 → ℕ) (hd0 : d_arch 0 = 2) (_ : d_arch (Fin.last 1) = 1)
      (p : Fin 3 → ℕ) (hp0 : p 0 = 2) (hpL : p (Fin.last 2) = 1)
      (b : Euc(2) → Euc(2)) (σ : Euc(2) → Matrix (Fin 2) (Fin 2) ℝ)
      (ℱ_tr : Fin 2 → Filtration ℝ≥0 mΩ) (B_tr : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ)
      (hB_tr : ∀ r : Fin 2, IsFilteredIndepPreBrownian (ℱ_tr r) (B_tr r) P)
      (X_tr : Fin 2 → ℝ≥0 → Ω → Euc(2)) (ℱ_te : Filtration ℝ≥0 mΩ) (B_te : Fin 2 → ℝ≥0 → Ω → ℝ)
      (hB_te : IsFilteredIndepPreBrownian ℱ_te B_te P) (X_te : ℝ≥0 → Ω → Euc(2))
      (θ_fn : Fin 2 → (Fin 2 → Fin 2 → Euc(2)) → ReLUNetworkParams 1 p),
      b 0 ≠ 0 ∧ IsMultidimLipschitzCoeff b σ 1 ∧ (∀ x, IsUnit (σ x)) ∧
      (∀ i : Fin 2, IsCompositeHolderOn 0 d_arch (fun _ ↦ 1) (fun _ ↦ 2) 1
        ((fun y : Fin (d_arch 0) → ℝ ↦ y ∘ Fin.cast hd0.symm) ⁻¹' boxSet 2 (-1) 1)
        (fun y _ ↦ (b (WithLp.toLp 2 (y ∘ Fin.cast hd0.symm))).ofLp i)) ∧
      (∀ r : Fin 2, SolvesMultidimItoSDE (hB_tr r) 1 (fun _ ↦ 0) b σ (X_tr r)) ∧
      SolvesMultidimItoSDE hB_te 1 (fun _ ↦ 0) b σ X_te ∧
      iIndepFun (fun (r : Fin 2) ω (t : Icc (0 : ℝ≥0) 1) ↦ X_tr r t.1 ω) P ∧
      IndepFun (fun ω r (t : Icc (0 : ℝ≥0) 1) ↦ X_tr r t.1 ω)
        (fun ω (t : Icc (0 : ℝ≥0) 1) ↦ X_te t.1 ω) P ∧
      (∀ r : Fin 2, IdentDistrib (fun ω (t : Icc (0 : ℝ≥0) 1) ↦ X_tr r t.1 ω)
        (fun ω t ↦ X_te t.1 ω) P P) ∧
      (∀ i, Measurable (fun d_tr ↦ ReLUNetworkParams.flattenEquiv 1 p (θ_fn i d_tr))) ∧
      (∀ i d_tr, θ_fn i d_tr ∈ sparseReLUParams 1 p 2 1) ∧
      driftOptGap P 1 1 2 X_tr 2 1 (boxSet 2 (-1) 1) hp0 hpL
        (fun ω i ↦ θ_fn i (fun r m ↦ X_tr r (uniformGridTime 1 1 m.1) ω)) = 0 := by
  let P : Measure (Fin 3 → WienerPath2) := prodWienerMeasure 3
  have hprob : IsProbabilityMeasure P := by unfold P prodWienerMeasure; infer_instance
  let pathSingle : WienerPath2 → (Icc (0 : ℝ≥0) 1 → Euc(2)) := fun ω₀ t ↦
    (t.1 : ℝ) • witnessDriftVec +
      WithLp.toLp 2 (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 2) i t.1 ω₀)
  have hpath_meas : Measurable pathSingle := Measurable.of_eval fun t ↦ measurable_const.add
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess t.1).comp (measurable_pi_apply i)))
  have hall_indep : iIndepFun (fun k (ω : Fin 3 → WienerPath2) ↦ pathSingle (ω k)) P := by
    unfold P prodWienerMeasure
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ pathSingle) (fun _ ↦ hpath_meas)
  have hY_meas (k : Fin 3) : Measurable (fun ω : Fin 3 → WienerPath2 ↦ pathSingle (ω k)) :=
    hpath_meas.comp (measurable_pi_apply k)
  refine ⟨Fin 3 → WienerPath2, inferInstance, P, hprob, witnessCompWidths, hd0_wit, hdL_wit,
    witnessNetWidths, hp0_wit, hpL_wit, witnessDrift, witnessDiff,
    fun r ↦ prodWienerFiltration r.castSucc, fun r ↦ prodWienerBrownian r.castSucc,
    fun r ↦ isFilteredIndepPreBrownian_prodWiener r.castSucc, fun r ↦ prodDriftedPath r.castSucc,
    prodWienerFiltration (Fin.last 2), prodWienerBrownian (Fin.last 2),
    isFilteredIndepPreBrownian_prodWiener (Fin.last 2), prodDriftedPath (Fin.last 2),
    clampedSampleMeanEst 2, ?_, isMultidimLipschitzCoeff_witness, fun _ ↦ isUnit_one,
    isCompositeHolderOn_witnessDrift, fun r ↦ solvesMultidimItoSDE_prodDriftedPath r.castSucc 1,
    solvesMultidimItoSDE_prodDriftedPath (Fin.last 2) 1,
    hall_indep.precomp (Fin.castSucc_injective 2), ?_, fun r ↦ ?_,
    measurable_flatten_clampedSampleMeanEst 2,
    fun _ _ ↦ constBiasNet_mem_sparseReLUParams (abs_clampUnit_le_one _),
    driftOptGap_clampedSampleMeanEst_eq_zero (by decide)⟩
  · intro h0; have hval := congrArg (fun v : Euc(2) ↦ v.ofLp 0) h0
    simp [witnessDrift, witnessDriftVec] at hval
  · let S : Finset (Fin 3) := Finset.univ.image Fin.castSucc
    let Tset : Finset (Fin 3) := {Fin.last 2}
    have hdisj : Disjoint S Tset := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨r, _, hr⟩; exact (Fin.castSucc_lt_last r).ne hr
    let idxTe : ↥Tset := ⟨Fin.last 2, Finset.mem_singleton_self _⟩
    exact (hall_indep.indepFun_finset S Tset hdisj hY_meas).comp
      (φ := fun g (r : Fin 2) ↦ g ⟨r.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
      (ψ := fun g ↦ g idxTe) (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      (Measurable.of_eval fun t ↦ (measurable_pi_apply t).comp (measurable_pi_apply idxTe))
  · have hmp1 := measurePreserving_eval (fun _ : Fin 3 ↦ piGluedWienerMeasure (Fin 2)) r.castSucc
    have hmp2 :=
      measurePreserving_eval (fun _ : Fin 3 ↦ piGluedWienerMeasure (Fin 2)) (Fin.last 2)
    refine { aemeasurable_fst := (hpath_meas.comp (measurable_pi_apply _)).aemeasurable
             aemeasurable_snd := (hpath_meas.comp (measurable_pi_apply _)).aemeasurable
             map_eq := ?_ }
    change Measure.map (pathSingle ∘ Function.eval r.castSucc) P =
      Measure.map (pathSingle ∘ Function.eval (Fin.last 2)) P
    dsimp only [P, prodWienerMeasure]
    rw [← Measure.map_map hpath_meas (measurable_pi_apply _),
      ← Measure.map_map hpath_meas (measurable_pi_apply _), hmp1.map_eq, hmp2.map_eq]

/-- **Sharpness of compact domain localization `𝒦`** on canonical 1D Wiener space: a 1D
globally Lipschitz Itô diffusion `X_t = 3 + t + B_t` starting outside `𝒦 = [-1, 1]` yields
`discreteDriftErrorOn = 0` while `1 ≤ discreteDriftError`. -/
theorem exists_discreteDriftError_ge_one_outside_compact :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (𝒦 : Set (Fin 1 → ℝ)) (b : Euc(1) → Euc(1)) (σ : Euc(1) → Matrix (Fin 1) (Fin 1) ℝ)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 1 → ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredIndepPreBrownian ℱ B P) (X₀ : Ω → Euc(1)) (X : ℝ≥0 → Ω → Euc(1)),
      IsCompact 𝒦 ∧ MeasurableSet 𝒦 ∧ 𝒦.Nonempty ∧
      IsMultidimLipschitzCoeff b σ 1 ∧ (∀ x, IsUnit (σ x)) ∧
      (∀ ω, (X₀ ω).ofLp ∉ 𝒦) ∧ SolvesMultidimItoSDE hB 1 X₀ b σ X ∧
      (∀ (L : ℕ) (p : Fin (L + 2) → ℕ) (hp0 : p 0 = 1) (hpL : p (Fin.last (L + 1)) = 1)
        (θhat : Ω → Fin 1 → ReLUNetworkParams L p),
        discreteDriftErrorOn P 1 1 X 𝒦 (fun ω ↦ neuralDriftEstimator hp0 hpL 𝒦 (θhat ω)) b =
          0 ∧
        1 ≤ discreteDriftError P 1 1 X (fun ω ↦ neuralDriftEstimator hp0 hpL 𝒦 (θhat ω)) b) := by
  let Ω := Fin 1 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 1)
  let 𝒦 : Set (Fin 1 → ℝ) := boxSet 1 (-1) 1
  let b : Euc(1) → Euc(1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  let σ : Euc(1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let B : Fin 1 → ℝ≥0 → Ω → ℝ := fun i t ω ↦ piGluedWienerProcess (Fin 1) i t ω
  have hB_meas : ∀ t : ℝ≥0, StronglyMeasurable fun (ω : Ω) (i : Fin 1) ↦ B i t ω := fun t ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    Filtration.natural (fun t ω i ↦ B i t ω) hB_meas
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    (isIndepPreBrownian_piGluedWienerProcess (Fin 1)).isFilteredIndepPreBrownian_natural hB_meas
  let X₀ : Ω → Euc(1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 3)
  let X : ℝ≥0 → Ω → Euc(1) := fun t ω ↦ WithLp.toLp 2 (fun i ↦ 3 + (t : ℝ) + B i t ω)
  have h𝒦_ne : 𝒦.Nonempty := boxSet_nonempty 1 (by norm_num : (-1 : ℝ) ≤ 1)
  have hcoeff : IsMultidimLipschitzCoeff b σ 1 := by
    rw [isMultidimLipschitzCoeff_iff]
    refine ⟨zero_le_one, fun _ _ ↦ by simp [b], fun _ _ ↦ ?_⟩
    simp only [σ, sub_self, sdeFrobeniusSq_zero]; positivity
  have hX₀_out : ∀ ω, (X₀ ω).ofLp ∉ 𝒦 := fun ω hmem ↦ by
    have h0 := (mem_boxSet_iff.mp hmem 0).2
    norm_num [X₀] at h0
  have hsol : SolvesMultidimItoSDE hB 1 X₀ b σ X := by
    rw [solvesMultidimItoSDE_iff]
    refine ⟨fun t ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp_stronglyMeasurable
        (stronglyMeasurable_const.add (Filtration.stronglyAdapted_natural hB_meas t)),
      .of_forall fun ω ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun i ↦
          (continuous_const.add continuous_subtype_val).add (continuous_gluedWienerProcess (ω i))),
      fun _ ↦ .of_forall fun _ ↦
        (continuousOn_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self,
      fun _ _ ↦ (TauCeti.locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const,
      fun t _ i ↦ ?_⟩
    rcases Fin.eq_zero i with rfl
    have hB_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ B 0 t ω :=
      .of_forall fun ω ↦ continuous_gluedWienerProcess (ω 0)
    have h1 := ((hB.coord_isFilteredPreBrownianReal 0).localItoIntegral_one_indist
      hB_cont).ae_eq_eval t
    filter_upwards [h1] with ω hω
    rw [multiLocalItoIntegral_apply, Fin.sum_univ_one]
    change (X t ω).ofLp 0 = (X₀ ω).ofLp 0 +
      (∫ s in (0 : ℝ)..(t : ℝ), (b (X s.toNNReal ω)).ofLp 0) +
      (hB.coord_isFilteredPreBrownianReal 0).localItoIntegral 1 t ω
    rw [hω]
    simp [X, X₀, b]
  refine ⟨Ω, inferInstance, P, inferInstance, 𝒦, b, σ, ℱ, B, hB, X₀, X,
    isCompact_boxSet 1 (-1) 1, (isCompact_boxSet 1 (-1) 1).isClosed.measurableSet, h𝒦_ne,
    hcoeff, fun _ ↦ isUnit_one, hX₀_out, hsol, ?_⟩
  intro L p hp0 hpL θhat
  have hnotMem (ω : Ω) : (X 0 ω).ofLp ∉ 𝒦 := by
    rw [mem_boxSet_iff]; intro h; have h0 := (h 0).2
    simp [X, B, piGluedWienerProcess_apply, gluedWienerProcess_zero] at h0
  refine ⟨by rw [discreteDriftErrorOn_def]
             simp [Finset.range_one, indicator_of_notMem (hnotMem _)], ?_⟩
  rw [discreteDriftError_def]
  have hnorm (ω : Ω) : ‖neuralDriftEstimator hp0 hpL 𝒦 (θhat ω) (X 0 ω) - b (X 0 ω)‖ ^ 2 = 1 := by
    rw [neuralDriftEstimator_of_notMem hp0 hpL _ (hnotMem ω), zero_sub, norm_neg,
      euclideanSpace_norm_sq]; simp [b]
  simp [Finset.range_one, hnorm]

/-- At sample size `n = 1`, `compositeHolderRate 1 q t β * Real.log 1 ^ 3 = 0`. -/
theorem compositeHolderRate_mul_log_zero_at_n_one (q : ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) : compositeHolderRate 1 q t β * Real.log (1 : ℝ) ^ 3 = 0 := by simp

private lemma clampUnit_eq_drift0_iff (z : ℝ) : clampUnit (1 / 16 + z) = 1 / 16 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · unfold clampUnit at h; rcases lt_trichotomy z 0 with hz | rfl | hz
    · linarith [show max (-1) (min 1 (1 / 16 + z)) < 1 / 16 from
        max_lt (by norm_num) ((min_le_right 1 _).trans_lt (by linarith))]
    · rfl
    · linarith [show 1 / 16 < max (-1) (min 1 (1 / 16 + z)) from
        (lt_min (by norm_num) (by linarith)).trans_le (le_max_right _ _)]
  · rintro rfl; unfold clampUnit
    rw [add_zero, min_eq_right (by norm_num), max_eq_right (by norm_num)]

/-- **Sharpness of the sample-size threshold `2 ≤ n`**: at `n = 1`, for a 2-dimensional drifted
Wiener process with `b(0) ≠ 0`, `driftOptGap = 0` yet `0 < discreteDriftErrorOn`, whereas
`compositeHolderRate 1 q t β * Real.log 1 ^ 3 = 0`. -/
theorem exists_discreteDriftErrorOn_pos_at_n_one :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (d_arch : Fin 2 → ℕ) (hd0 : d_arch 0 = 2) (_ : d_arch (Fin.last 1) = 1)
      (p : Fin 3 → ℕ) (hp0 : p 0 = 2) (hpL : p (Fin.last 2) = 1)
      (b : Euc(2) → Euc(2)) (σ : Euc(2) → Matrix (Fin 2) (Fin 2) ℝ)
      (ℱ_tr : Fin 1 → Filtration ℝ≥0 mΩ) (B_tr : Fin 1 → Fin 2 → ℝ≥0 → Ω → ℝ)
      (hB_tr : ∀ r : Fin 1, IsFilteredIndepPreBrownian (ℱ_tr r) (B_tr r) P)
      (X_tr : Fin 1 → ℝ≥0 → Ω → Euc(2)) (ℱ_te : Filtration ℝ≥0 mΩ) (B_te : Fin 2 → ℝ≥0 → Ω → ℝ)
      (hB_te : IsFilteredIndepPreBrownian ℱ_te B_te P) (X_te : ℝ≥0 → Ω → Euc(2))
      (θ_fn : Fin 2 → (Fin 1 → Fin 2 → Euc(2)) → ReLUNetworkParams 1 p),
      b 0 ≠ 0 ∧ IsMultidimLipschitzCoeff b σ 1 ∧ (∀ x, IsUnit (σ x)) ∧
      (∀ i : Fin 2, IsCompositeHolderOn 0 d_arch (fun _ ↦ 1) (fun _ ↦ 2) 1
        ((fun y : Fin (d_arch 0) → ℝ ↦ y ∘ Fin.cast hd0.symm) ⁻¹' boxSet 2 (-1) 1)
        (fun y _ ↦ (b (WithLp.toLp 2 (y ∘ Fin.cast hd0.symm))).ofLp i)) ∧
      (∀ r : Fin 1, SolvesMultidimItoSDE (hB_tr r) 1 (fun _ ↦ 0) b σ (X_tr r)) ∧
      SolvesMultidimItoSDE hB_te 1 (fun _ ↦ 0) b σ X_te ∧
      iIndepFun (fun (r : Fin 1) ω (t : Icc (0 : ℝ≥0) 1) ↦ X_tr r t.1 ω) P ∧
      IndepFun (fun ω r (t : Icc (0 : ℝ≥0) 1) ↦ X_tr r t.1 ω)
        (fun ω (t : Icc (0 : ℝ≥0) 1) ↦ X_te t.1 ω) P ∧
      (∀ r : Fin 1, IdentDistrib (fun ω (t : Icc (0 : ℝ≥0) 1) ↦ X_tr r t.1 ω)
        (fun ω t ↦ X_te t.1 ω) P P) ∧
      (∀ i, Measurable (fun d_tr ↦ ReLUNetworkParams.flattenEquiv 1 p (θ_fn i d_tr))) ∧
      (∀ i d_tr, θ_fn i d_tr ∈ sparseReLUParams 1 p 2 1) ∧
      driftOptGap P 1 1 1 X_tr 2 1 (boxSet 2 (-1) 1) hp0 hpL
        (fun ω i ↦ θ_fn i (fun r m ↦ X_tr r (uniformGridTime 1 1 m.1) ω)) = 0 ∧
      0 < discreteDriftErrorOn P 1 1 X_te (boxSet 2 (-1) 1)
        (fun ω ↦ neuralDriftEstimator hp0 hpL (boxSet 2 (-1) 1)
          (fun i ↦ θ_fn i (fun r m ↦ X_tr r (uniformGridTime 1 1 m.1) ω))) b := by
  let P : Measure (Fin 2 → WienerPath2) := prodWienerMeasure 2
  have hprob : IsProbabilityMeasure P := by unfold P prodWienerMeasure; infer_instance
  let pathSingle : WienerPath2 → (Icc (0 : ℝ≥0) 1 → Euc(2)) := fun ω₀ t ↦
    (t.1 : ℝ) • witnessDriftVec +
      WithLp.toLp 2 (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 2) i t.1 ω₀)
  have hpath_meas : Measurable pathSingle := Measurable.of_eval fun t ↦ measurable_const.add
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess t.1).comp (measurable_pi_apply i)))
  have hall_indep : iIndepFun (fun k (ω : Fin 2 → WienerPath2) ↦ pathSingle (ω k)) P := by
    unfold P prodWienerMeasure
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ pathSingle) (fun _ ↦ hpath_meas)
  have hY_meas (k : Fin 2) : Measurable (fun ω : Fin 2 → WienerPath2 ↦ pathSingle (ω k)) :=
    hpath_meas.comp (measurable_pi_apply k)
  let θhat : (Fin 2 → WienerPath2) → Fin 2 → ReLUNetworkParams 1 witnessNetWidths := fun ω i ↦
    clampedSampleMeanEst 1 i (fun r m ↦ prodDriftedPath r.castSucc (uniformGridTime 1 1 m.1) ω)
  refine ⟨Fin 2 → WienerPath2, inferInstance, P, hprob, witnessCompWidths, hd0_wit, hdL_wit,
    witnessNetWidths, hp0_wit, hpL_wit, witnessDrift, witnessDiff,
    fun r ↦ prodWienerFiltration r.castSucc, fun r ↦ prodWienerBrownian r.castSucc,
    fun r ↦ isFilteredIndepPreBrownian_prodWiener r.castSucc, fun r ↦ prodDriftedPath r.castSucc,
    prodWienerFiltration (Fin.last 1), prodWienerBrownian (Fin.last 1),
    isFilteredIndepPreBrownian_prodWiener (Fin.last 1), prodDriftedPath (Fin.last 1),
    clampedSampleMeanEst 1, ?_, isMultidimLipschitzCoeff_witness, fun _ ↦ isUnit_one,
    isCompositeHolderOn_witnessDrift, fun r ↦ solvesMultidimItoSDE_prodDriftedPath r.castSucc 1,
    solvesMultidimItoSDE_prodDriftedPath (Fin.last 1) 1,
    hall_indep.precomp (Fin.castSucc_injective 1), ?_, fun r ↦ ?_,
    measurable_flatten_clampedSampleMeanEst 1,
    fun _ _ ↦ constBiasNet_mem_sparseReLUParams (abs_clampUnit_le_one _),
    driftOptGap_clampedSampleMeanEst_eq_zero le_rfl, ?_⟩
  · intro h0; have hval := congrArg (fun v : Euc(2) ↦ v.ofLp 0) h0
    simp [witnessDrift, witnessDriftVec] at hval
  · let S : Finset (Fin 2) := Finset.univ.image Fin.castSucc
    let Tset : Finset (Fin 2) := {Fin.last 1}
    have hdisj : Disjoint S Tset := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨r, _, hr⟩; exact (Fin.castSucc_lt_last r).ne hr
    let idxTe : ↥Tset := ⟨Fin.last 1, Finset.mem_singleton_self _⟩
    exact (hall_indep.indepFun_finset S Tset hdisj hY_meas).comp
      (φ := fun g (r : Fin 1) ↦ g ⟨r.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
      (ψ := fun g ↦ g idxTe) (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      (Measurable.of_eval fun t ↦ (measurable_pi_apply t).comp (measurable_pi_apply idxTe))
  · have hmp1 := measurePreserving_eval (fun _ : Fin 2 ↦ piGluedWienerMeasure (Fin 2)) r.castSucc
    have hmp2 :=
      measurePreserving_eval (fun _ : Fin 2 ↦ piGluedWienerMeasure (Fin 2)) (Fin.last 1)
    refine { aemeasurable_fst := (hpath_meas.comp (measurable_pi_apply _)).aemeasurable
             aemeasurable_snd := (hpath_meas.comp (measurable_pi_apply _)).aemeasurable
             map_eq := ?_ }
    change Measure.map (pathSingle ∘ Function.eval r.castSucc) P =
      Measure.map (pathSingle ∘ Function.eval (Fin.last 1)) P
    dsimp only [P, prodWienerMeasure]
    rw [← Measure.map_map hpath_meas (measurable_pi_apply _),
      ← Measure.map_map hpath_meas (measurable_pi_apply _), hmp1.map_eq, hmp2.map_eq]
  · have hd_tr_meas : Measurable fun (ω : Fin 2 → WienerPath2) (r : Fin 1) (m : Fin 2) ↦
        prodDriftedPath r.castSucc (uniformGridTime 1 1 m.1) ω :=
      Measurable.of_eval fun r ↦ Measurable.of_eval fun m ↦
        measurable_prodDriftedPath r.castSucc (uniformGridTime 1 1 m.1)
    have hb_bdd : ∀ z ∈ boxSet 2 (-1) 1, ‖witnessDrift (WithLp.toLp 2 z)‖ ≤ Real.sqrt 2 * 1 :=
      fun _ hz ↦ norm_le_sqrt_mul_of_forall_isCompositeHolderOn hd0_wit hdL_wit zero_le_one
        isCompositeHolderOn_witnessDrift hz
    have hint := (integrable_and_discreteDriftErrorOn_neuralDriftEstimator_le P 1 1
      (prodDriftedPath (Fin.last 1))
      (fun m _ ↦ measurable_prodDriftedPath (Fin.last 1) (uniformGridTime 1 1 m))
      (isCompact_boxSet 2 (-1) 1).isClosed.measurableSet hp0_wit hpL_wit zero_le_one
      isMultidimLipschitzCoeff_witness.continuous_drift.measurable hb_bdd
      (fun i ↦ (measurable_flatten_clampedSampleMeanEst 1 i).comp hd_tr_meas)
      (fun _ _ ↦ constBiasNet_mem_sparseReLUParams (abs_clampUnit_le_one _))).1
    refine lt_of_lt_of_le ?_ (coordDriftErrorOn_le_discreteDriftErrorOn P 1 1
      (prodDriftedPath (Fin.last 1)) (boxSet 2 (-1) 1)
      (fun ω ↦ neuralDriftEstimator hp0_wit hpL_wit (boxSet 2 (-1) 1) (θhat ω)) witnessDrift hint 0)
    have h0_mem : (0 : Fin 2 → ℝ) ∈ boxSet 2 (-1) 1 := by rw [mem_boxSet_iff]; intro _; norm_num
    have hpt (ω : Fin 2 → WienerPath2) :
        ((1 : ℕ) : ℝ)⁻¹ * (∑ m ∈ Finset.range 1, (boxSet 2 (-1) 1).indicator
          (fun z ↦ ((neuralDriftEstimator hp0_wit hpL_wit (boxSet 2 (-1) 1) (θhat ω)
              (WithLp.toLp 2 z)).ofLp 0 - (witnessDrift (WithLp.toLp 2 z)).ofLp 0) ^ 2)
          ((prodDriftedPath (Fin.last 1) (uniformGridTime 1 1 m) ω).ofLp)) =
        (clampUnit (1 / 16 + prodWienerBrownian 0 0 1 ω) - 1 / 16) ^ 2 := by
      have hte0 : (prodDriftedPath (Fin.last 1) 0 ω).ofLp = 0 := by
        ext j; simp [prodDriftedPath, prodWienerBrownian, gluedWienerProcess_zero]
      simp only [Nat.cast_one, inv_one, one_mul, Finset.range_one, Finset.sum_singleton,
        uniformGridTime_zero, hte0, indicator_of_mem h0_mem, neuralDriftEstimator_apply, θhat,
        clampedSampleMeanEst, constBiasNet_evalNet, Fin.sum_univ_one]
      simp [prodDriftedPath, witnessDrift, witnessDriftVec, prodWienerBrownian,
        gluedWienerProcess_zero, uniformGridTime_apply]
    rw [coordDriftErrorOn_def]; simp_rw [hpt]; by_contra hnot; push Not at hnot
    have hint0 : Integrable (fun ω : Fin 2 → WienerPath2 ↦
        (clampUnit (1 / 16 + prodWienerBrownian 0 0 1 ω) - 1 / 16) ^ 2) P :=
      (hint 0).congr (.of_forall hpt)
    have hzero : ∫ ω, (clampUnit (1 / 16 + prodWienerBrownian 0 0 1 ω) - 1 / 16) ^ 2 ∂P = 0 :=
      le_antisymm hnot (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint0).mp hzero
    have hW_ae : (prodWienerBrownian 0 0 1 - prodWienerBrownian 0 0 0 :
        (Fin 2 → WienerPath2) → ℝ) =ᵐ[P] 0 := by
      filter_upwards [hae] with ω hω
      have hcl := sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
      have h10 : prodWienerBrownian 0 0 0 ω = 0 := by
        simp [prodWienerBrownian, gluedWienerProcess_zero]
      change prodWienerBrownian 0 0 1 ω - prodWienerBrownian 0 0 0 ω = 0
      rw [h10, sub_zero]; exact (clampUnit_eq_drift0_iff _).mp hcl
    have hB0 := (isFilteredIndepPreBrownian_prodWiener (m := 2) 0).coord_isFilteredPreBrownianReal 0
    have hlaw := hB0.toIsPreBrownianReal.hasLaw_sub_of_le (zero_le_one : (0 : ℝ≥0) ≤ 1)
    have hvar1 : variance (prodWienerBrownian 0 0 1 - prodWienerBrownian 0 0 0) P = 1 := by
      rw [hlaw.variance_eq, variance_id_gaussianReal]; simp
    have hvar0 : variance (prodWienerBrownian 0 0 1 - prodWienerBrownian 0 0 0) P = 0 := by
      rw [variance_congr hW_ae, variance_zero]
    linarith

end Witnesses

end PaperLib.ProbabilityTheory
