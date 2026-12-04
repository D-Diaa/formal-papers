/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Geometric.ComplexField
public import PaperLib.Analysis.SequenceSpace.Basic

/-!
# Türkmen–Başar Geometric Sequence Spaces and Exponential–Logarithmic Transfers

This module defines the Türkmen–Başar geometric sequence space membership predicates
`GeometricCalculus.MemGeomLInfty`, `GeometricCalculus.MemGeomC`, `GeometricCalculus.MemGeomC0`,
and `GeometricCalculus.MemGeomLp` over arbitrary seminormed spaces `E`, establishes geometric
series summability equivalences on `GeomReal`, proves exact equivalences with classical sequence
spaces in `SequenceSpace`, and constructs the pointwise `ℝ`-linear coordinate equivalences
`GeometricCalculus.seqExpRealEquiv` and `GeometricCalculus.seqExpComplexEquiv`.

## Main declarations

* `GeometricCalculus.summable_ofReal_iff`, `GeometricCalculus.summable_geomReal_iff_toReal`.
* `GeometricCalculus.MemGeomLInfty`, `GeometricCalculus.MemGeomC`, `GeometricCalculus.MemGeomC0`,
  `GeometricCalculus.MemGeomLp`.
* `GeometricCalculus.memGeomLInfty_iff_memLInftySeq`,
  `GeometricCalculus.memGeomC_iff_memConvergentSeq`, `GeometricCalculus.memGeomC0_iff_memC0Seq`,
  `GeometricCalculus.memGeomLp_iff_summable`.
* `GeometricCalculus.memGeomLInfty_geomReal_iff`, `GeometricCalculus.memGeomC_geomReal_iff`,
  `GeometricCalculus.memGeomC0_geomReal_iff`, `GeometricCalculus.memGeomLp_geomReal_iff`,
  `GeometricCalculus.memGeomLInfty_geomComplex_iff`, `GeometricCalculus.memGeomC_geomComplex_iff`,
  `GeometricCalculus.memGeomC0_geomComplex_iff`, `GeometricCalculus.memGeomLp_geomComplex_iff`.
* `GeometricCalculus.seqExpRealEquiv`, `GeometricCalculus.seqExpComplexEquiv`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace GeometricCalculus

/-! ### Geometric Series Transfer Between `ℝ` and `GeomReal` -/

section GeomSummable

/-- A real sequence `a` is summable iff its geometric exponential lift `k ↦ GeomReal.ofReal (a k)`
is summable in `GeomReal`. -/
theorem summable_ofReal_iff {ι : Type*} {a : ι → ℝ} :
    Summable (fun k ↦ GeomReal.ofReal (a k)) ↔ Summable a := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x.toReal, ?_⟩
    have hcont : Tendsto (fun s : Finset ι ↦ (∑ k ∈ s, GeomReal.ofReal (a k)).toReal)
        atTop (𝓝 x.toReal) :=
      (GeomReal.expHomeo.symm.continuous.tendsto x).comp hx
    exact hcont.congr fun s ↦ by simp [GeomReal.toReal_sum]
  · rintro ⟨r, hr⟩
    refine ⟨GeomReal.ofReal r, ?_⟩
    have hcont : Tendsto (fun s : Finset ι ↦ GeomReal.ofReal (∑ k ∈ s, a k))
        atTop (𝓝 (GeomReal.ofReal r)) :=
      (GeomReal.expHomeo.continuous.tendsto r).comp hr
    exact hcont.congr fun s ↦ map_sum GeomReal.ofReal a s

/-- A sequence `u : ι → GeomReal` is summable in `GeomReal` iff `k ↦ (u k).toReal` is summable
in `ℝ`. -/
theorem summable_geomReal_iff_toReal {ι : Type*} {u : ι → GeomReal} :
    Summable u ↔ Summable (fun k ↦ (u k).toReal) := by
  have heq : u = fun k ↦ GeomReal.ofReal (u k).toReal :=
    funext fun k ↦ (GeomReal.ofReal_toReal _).symm
  conv_lhs => rw [heq]
  exact summable_ofReal_iff

end GeomSummable

/-! ### Membership Predicates for Geometric Sequence Spaces -/

section Predicates

/-- Membership in geometric `ℓ_∞(G)`: `k ↦ exp ‖x k‖` is bounded above. -/
def MemGeomLInfty {E : Type*} [Norm E] (x : ℕ → E) : Prop :=
  BddAbove (Set.range fun k ↦ Real.exp ‖x k‖)

theorem memGeomLInfty_def {E : Type*} [Norm E] (x : ℕ → E) :
    MemGeomLInfty x ↔ BddAbove (Set.range fun k ↦ Real.exp ‖x k‖) := Iff.rfl

/-- Membership in geometric `c(G)`: the sequence `x` converges in `E`. -/
def MemGeomC {E : Type*} [TopologicalSpace E] (x : ℕ → E) : Prop :=
  ∃ l : E, Tendsto x atTop (𝓝 l)

theorem memGeomC_def {E : Type*} [TopologicalSpace E] (x : ℕ → E) :
    MemGeomC x ↔ ∃ l : E, Tendsto x atTop (𝓝 l) := Iff.rfl

/-- Membership in geometric `c₀(G)`: the sequence `x` converges to `0 : E`. -/
def MemGeomC0 {E : Type*} [TopologicalSpace E] [Zero E] (x : ℕ → E) : Prop :=
  Tendsto x atTop (𝓝 0)

theorem memGeomC0_def {E : Type*} [TopologicalSpace E] [Zero E] (x : ℕ → E) :
    MemGeomC0 x ↔ Tendsto x atTop (𝓝 0) := Iff.rfl

/-- Membership in geometric `ℓ_p(G)`: `k ↦ GeomReal.ofReal (‖x k‖ ^ p)` is summable in
`GeomReal`. -/
def MemGeomLp {E : Type*} [Norm E] (p : ℝ) (x : ℕ → E) : Prop :=
  Summable fun k ↦ GeomReal.ofReal (‖x k‖ ^ p)

theorem memGeomLp_def {E : Type*} [Norm E] (p : ℝ) (x : ℕ → E) :
    MemGeomLp p x ↔ Summable fun k ↦ GeomReal.ofReal (‖x k‖ ^ p) := Iff.rfl

/-- Equivalence between geometric boundedness `MemGeomLInfty` and `SequenceSpace.MemLInftySeq`. -/
@[grind =]
theorem memGeomLInfty_iff_memLInftySeq {E : Type*} [Norm E] {x : ℕ → E} :
    MemGeomLInfty x ↔ SequenceSpace.MemLInftySeq x := by
  rw [memGeomLInfty_def, SequenceSpace.memLInftySeq_def]
  constructor
  · rintro ⟨C, hC⟩
    have h0 : 0 < C := (Real.exp_pos ‖x 0‖).trans_le (hC ⟨0, rfl⟩)
    refine ⟨Real.log C, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (Real.log_le_log (Real.exp_pos _) (hC ⟨k, rfl⟩)).trans_eq' (Real.log_exp _)
  · rintro ⟨M, hM⟩
    refine ⟨Real.exp M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact Real.exp_le_exp.2 (hM ⟨k, rfl⟩)

/-- Equivalence between `MemGeomC` and `SequenceSpace.MemConvergentSeq`. -/
@[grind =]
theorem memGeomC_iff_memConvergentSeq {E : Type*} [TopologicalSpace E] {x : ℕ → E} :
    MemGeomC x ↔ SequenceSpace.MemConvergentSeq x := by
  rw [memGeomC_def, SequenceSpace.memConvergentSeq_def]

/-- Equivalence between `MemGeomC0` and `SequenceSpace.MemC0Seq`. -/
@[grind =]
theorem memGeomC0_iff_memC0Seq {E : Type*} [TopologicalSpace E] [Zero E] {x : ℕ → E} :
    MemGeomC0 x ↔ SequenceSpace.MemC0Seq x := by
  rw [memGeomC0_def, SequenceSpace.memC0Seq_def]

/-- Equivalence between `MemGeomLp` and `Summable (fun k ↦ ‖x k‖ ^ p)`. -/
@[grind =]
theorem memGeomLp_iff_summable {E : Type*} [Norm E] {p : ℝ} {x : ℕ → E} :
    MemGeomLp p x ↔ Summable fun k ↦ ‖x k‖ ^ p := by
  rw [memGeomLp_def, summable_ofReal_iff]

end Predicates

/-! ### Exact `exp`/`log` Equivalences on `GeomReal` and `GeomComplex` -/

section ExpLogEquiv

/-- Characterization of `MemGeomLInfty` on `GeomReal` via `GeomReal.geomAbs`. -/
theorem memGeomLInfty_geomReal_iff_geomAbs {x : ℕ → GeomReal} :
    MemGeomLInfty x ↔ BddAbove (Set.range fun k ↦ (x k).geomAbs) := by
  simp only [memGeomLInfty_def, GeomReal.geomAbs_eq_exp_norm]

/-- Exact logarithmic equivalence between `MemGeomLInfty` on `GeomReal` and
`SequenceSpace.MemLInftySeq` on `ℝ`. -/
theorem memGeomLInfty_geomReal_iff {x : ℕ → GeomReal} :
    MemGeomLInfty x ↔ SequenceSpace.MemLInftySeq (fun k ↦ (x k).toReal) := by
  rw [memGeomLInfty_iff_memLInftySeq, SequenceSpace.memLInftySeq_def,
    SequenceSpace.memLInftySeq_def]
  simp only [Real.norm_eq_abs, GeomReal.norm_eq_abs_toReal]

/-- Exact exponential equivalence between `MemGeomLInfty` and `SequenceSpace.MemLInftySeq` on `ℝ`.
-/
@[simp]
theorem memGeomLInfty_ofReal_iff {a : ℕ → ℝ} :
    MemGeomLInfty (fun k ↦ GeomReal.ofReal (a k)) ↔ SequenceSpace.MemLInftySeq a := by
  simp [memGeomLInfty_geomReal_iff]

/-- Characterization of `MemGeomC` on `GeomReal` via ordinary real convergence of `.val`. -/
theorem memGeomC_geomReal_iff_val {x : ℕ → GeomReal} :
    MemGeomC x ↔ ∃ l : GeomReal, Tendsto (fun k ↦ (x k).val) atTop (𝓝 l.val) := by
  simp only [memGeomC_def, GeomReal.tendsto_iff]

/-- Exact logarithmic equivalence between `MemGeomC` on `GeomReal` and
`SequenceSpace.MemConvergentSeq` on `ℝ`. -/
theorem memGeomC_geomReal_iff {x : ℕ → GeomReal} :
    MemGeomC x ↔ SequenceSpace.MemConvergentSeq (fun k ↦ (x k).toReal) := by
  rw [memGeomC_def, SequenceSpace.memConvergentSeq_def]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l.toReal, (GeomReal.expHomeo.symm.continuous.tendsto l).comp hl⟩
  · rintro ⟨r, hr⟩
    refine ⟨GeomReal.ofReal r, ?_⟩
    exact ((GeomReal.expHomeo.continuous.tendsto r).comp hr).congr fun k ↦ by simp

/-- Exact exponential equivalence between `MemGeomC` and `SequenceSpace.MemConvergentSeq` on `ℝ`.
-/
@[simp]
theorem memGeomC_ofReal_iff {a : ℕ → ℝ} :
    MemGeomC (fun k ↦ GeomReal.ofReal (a k)) ↔ SequenceSpace.MemConvergentSeq a := by
  simp [memGeomC_geomReal_iff]

/-- Characterization of `MemGeomC0` on `GeomReal` via ordinary real convergence of `.val` to `1`.
-/
theorem memGeomC0_geomReal_iff_val {x : ℕ → GeomReal} :
    MemGeomC0 x ↔ Tendsto (fun k ↦ (x k).val) atTop (𝓝 1) := by
  rw [memGeomC0_def, GeomReal.tendsto_iff, GeomReal.val_zero]

/-- Exact logarithmic equivalence between `MemGeomC0` on `GeomReal` and
`SequenceSpace.MemC0Seq` on `ℝ`. -/
theorem memGeomC0_geomReal_iff {x : ℕ → GeomReal} :
    MemGeomC0 x ↔ SequenceSpace.MemC0Seq (fun k ↦ (x k).toReal) := by
  rw [memGeomC0_def, SequenceSpace.memC0Seq_def]
  constructor
  · intro h
    have h0 : GeomReal.expHomeo.symm 0 = 0 := by simp
    rw [← h0]
    exact ((GeomReal.expHomeo.symm.continuous.tendsto 0).comp h).congr fun k ↦ rfl
  · intro h
    have h0 : GeomReal.expHomeo 0 = 0 := map_zero GeomReal.ofReal
    rw [← h0]
    exact ((GeomReal.expHomeo.continuous.tendsto 0).comp h).congr fun k ↦ by simp

/-- Exact exponential equivalence between `MemGeomC0` and `SequenceSpace.MemC0Seq` on `ℝ`. -/
@[simp]
theorem memGeomC0_ofReal_iff {a : ℕ → ℝ} :
    MemGeomC0 (fun k ↦ GeomReal.ofReal (a k)) ↔ SequenceSpace.MemC0Seq a := by
  simp [memGeomC0_geomReal_iff]

/-- Exact logarithmic equivalence for `MemGeomLp` on `GeomReal`. -/
theorem memGeomLp_geomReal_iff {p : ℝ} {x : ℕ → GeomReal} :
    MemGeomLp p x ↔ Summable fun k ↦ ‖(x k).toReal‖ ^ p := by
  rw [memGeomLp_iff_summable]
  simp only [GeomReal.norm_eq_abs_toReal, Real.norm_eq_abs]

/-- Exact exponential equivalence for `MemGeomLp` on `ℝ`. -/
@[simp]
theorem memGeomLp_ofReal_iff {p : ℝ} {a : ℕ → ℝ} :
    MemGeomLp p (fun k ↦ GeomReal.ofReal (a k)) ↔ Summable fun k ↦ ‖a k‖ ^ p := by
  simp [memGeomLp_geomReal_iff]

/-- Characterization of `MemGeomLInfty` on `GeomComplex` via `GeomComplex.geomAbs`. -/
theorem memGeomLInfty_geomComplex_iff_geomAbs {z : ℕ → GeomComplex} :
    MemGeomLInfty z ↔ BddAbove (Set.range fun k ↦ (z k).geomAbs) := by
  simp only [memGeomLInfty_def, GeomComplex.geomAbs_def]

/-- Exact logarithmic equivalence between `MemGeomLInfty` on `GeomComplex` and
`SequenceSpace.MemLInftySeq` on `ℂ`. -/
theorem memGeomLInfty_geomComplex_iff {z : ℕ → GeomComplex} :
    MemGeomLInfty z ↔ SequenceSpace.MemLInftySeq (fun k ↦ (z k).toComplex) := by
  rw [memGeomLInfty_iff_memLInftySeq, SequenceSpace.memLInftySeq_def,
    SequenceSpace.memLInftySeq_def]
  simp only [GeomComplex.norm_def]

/-- Exact exponential equivalence between `MemGeomLInfty` and `SequenceSpace.MemLInftySeq` on `ℂ`.
-/
@[simp]
theorem memGeomLInfty_ofComplex_iff {u : ℕ → ℂ} :
    MemGeomLInfty (fun k ↦ GeomComplex.ofComplex (u k)) ↔ SequenceSpace.MemLInftySeq u := by
  simp [memGeomLInfty_geomComplex_iff]

/-- Exact logarithmic equivalence between `MemGeomC` on `GeomComplex` and
`SequenceSpace.MemConvergentSeq` on `ℂ`. -/
theorem memGeomC_geomComplex_iff {z : ℕ → GeomComplex} :
    MemGeomC z ↔ SequenceSpace.MemConvergentSeq (fun k ↦ (z k).toComplex) := by
  rw [memGeomC_def, SequenceSpace.memConvergentSeq_def]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l.toComplex, (GeomComplex.expComplexHomeo.symm.continuous.tendsto l).comp hl⟩
  · rintro ⟨w, hw⟩
    refine ⟨GeomComplex.ofComplex w, ?_⟩
    exact ((GeomComplex.expComplexHomeo.continuous.tendsto w).comp hw).congr fun k ↦ by simp

/-- Exact exponential equivalence between `MemGeomC` and `SequenceSpace.MemConvergentSeq` on `ℂ`.
-/
@[simp]
theorem memGeomC_ofComplex_iff {u : ℕ → ℂ} :
    MemGeomC (fun k ↦ GeomComplex.ofComplex (u k)) ↔ SequenceSpace.MemConvergentSeq u := by
  simp [memGeomC_geomComplex_iff]

/-- Exact logarithmic equivalence between `MemGeomC0` on `GeomComplex` and
`SequenceSpace.MemC0Seq` on `ℂ`. -/
theorem memGeomC0_geomComplex_iff {z : ℕ → GeomComplex} :
    MemGeomC0 z ↔ SequenceSpace.MemC0Seq (fun k ↦ (z k).toComplex) := by
  rw [memGeomC0_def, SequenceSpace.memC0Seq_def]
  constructor
  · intro h
    have h0 : GeomComplex.expComplexHomeo.symm 0 = 0 := by simp
    rw [← h0]
    exact ((GeomComplex.expComplexHomeo.symm.continuous.tendsto 0).comp h).congr fun k ↦ rfl
  · intro h
    have h0 : GeomComplex.expComplexHomeo 0 = 0 := GeomComplex.toComplex_injective (by simp)
    rw [← h0]
    exact ((GeomComplex.expComplexHomeo.continuous.tendsto 0).comp h).congr fun k ↦ by simp

/-- Exact exponential equivalence between `MemGeomC0` and `SequenceSpace.MemC0Seq` on `ℂ`. -/
@[simp]
theorem memGeomC0_ofComplex_iff {u : ℕ → ℂ} :
    MemGeomC0 (fun k ↦ GeomComplex.ofComplex (u k)) ↔ SequenceSpace.MemC0Seq u := by
  simp [memGeomC0_geomComplex_iff]

/-- Exact logarithmic equivalence for `MemGeomLp` on `GeomComplex`. -/
theorem memGeomLp_geomComplex_iff {p : ℝ} {z : ℕ → GeomComplex} :
    MemGeomLp p z ↔ Summable fun k ↦ ‖(z k).toComplex‖ ^ p := by
  rw [memGeomLp_iff_summable]
  simp only [GeomComplex.norm_def]

/-- Exact exponential equivalence for `MemGeomLp` on `ℂ`. -/
@[simp]
theorem memGeomLp_ofComplex_iff {p : ℝ} {u : ℕ → ℂ} :
    MemGeomLp p (fun k ↦ GeomComplex.ofComplex (u k)) ↔ Summable fun k ↦ ‖u k‖ ^ p := by
  simp [memGeomLp_geomComplex_iff]

/-- Pointwise `ℝ`-linear equivalence `(ℕ → ℝ) ≃ₗ[ℝ] (ℕ → GeomReal)` induced by `GeomReal.ofReal`.
-/
def seqExpRealEquiv : (ℕ → ℝ) ≃ₗ[ℝ] (ℕ → GeomReal) where
  toFun a k := GeomReal.ofReal (a k)
  invFun x k := (x k).toReal
  left_inv _ := funext fun _ ↦ GeomReal.toReal_ofReal _
  right_inv _ := funext fun _ ↦ GeomReal.ofReal_toReal _
  map_add' _ _ := funext fun _ ↦ map_add GeomReal.ofReal _ _
  map_smul' r a := funext fun k ↦ GeomReal.toReal_injective (by simp)

@[simp]
theorem seqExpRealEquiv_apply (a : ℕ → ℝ) (k : ℕ) : seqExpRealEquiv a k = GeomReal.ofReal (a k) :=
  rfl

@[simp]
theorem seqExpRealEquiv_symm_apply (x : ℕ → GeomReal) (k : ℕ) :
    seqExpRealEquiv.symm x k = (x k).toReal :=
  rfl

/-- Pointwise `ℝ`-linear equivalence `(ℕ → ℂ) ≃ₗ[ℝ] (ℕ → GeomComplex)` induced by
`GeomComplex.ofComplex`. -/
def seqExpComplexEquiv : (ℕ → ℂ) ≃ₗ[ℝ] (ℕ → GeomComplex) where
  toFun u k := GeomComplex.ofComplex (u k)
  invFun z k := (z k).toComplex
  left_inv _ := funext fun _ ↦ GeomComplex.toComplex_ofComplex _
  right_inv _ := funext fun _ ↦ GeomComplex.ofComplex_toComplex _
  map_add' _ _ := funext fun _ ↦ GeomComplex.toComplex_injective (by simp)
  map_smul' r u := funext fun k ↦ GeomComplex.toComplex_injective (by simp)

@[simp]
theorem seqExpComplexEquiv_apply (u : ℕ → ℂ) (k : ℕ) :
    seqExpComplexEquiv u k = GeomComplex.ofComplex (u k) :=
  rfl

@[simp]
theorem seqExpComplexEquiv_symm_apply (z : ℕ → GeomComplex) (k : ℕ) :
    seqExpComplexEquiv.symm z k = (z k).toComplex :=
  rfl

end ExpLogEquiv

end GeometricCalculus
