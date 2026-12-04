module

public import PaperLib.KnotTheory.TristramLevine.Nullity
public import Mathlib.Data.ZMod.Defs
public import TauCeti.KnotTheory.Grid.CrossingChange.Transpose

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.KnotTheory.Grid.TorusLink.UnknottingNumber
import TauCeti.KnotTheory.TristramLevine.Enlargement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Gordian Metric, Tristram--Levine Crossing Jumps, and Double-Cover Linking Bounds

This module develops three foundational obstructions and metric structures for classical unknotting
theory:

1. **Gordian metric and transpose mirror isometry on grid links.** Using the canonical extended
   Gordian metric `TauCeti.GridLink.crossingChangeGraph.edist` on `TauCeti.GridLink`, we bundle
   its metric axioms, unknotting-number specialization, and isometry under the grid-transpose
   mirror involution (`gordianDistance_metricTriangle_mirrorEq`), along with a concrete
   crossing-change witness. We also formalize signed `(u₊, u₋)` rank-1 band-twist chains
   (`SignedCrossingChain`) and their surgery distance `bandTwistEdist`.
2. **Cauchy interlacing and Tristram--Levine crossing-jump bounds.** From Hermitian eigenvalue
   interlacing and inertia indices in `PaperLib.KnotTheory.TristramLevine.Nullity`, we deduce
   codimension-1 submatrix jump bounds, the Murasugi--Tristram crossing-jump inequality
   `|σ_ω(V₊) - σ_ω(V₋)| ≤ 2`, iterated unknotting lower bounds, and signed rank-1 band-twist bounds
   on the unit circle (`tristramLevineSignature_crossingJump_leTwo`).
3. **Wendt--Nakanishi minimum-generator and Montesinos--Lickorish linking-form obstructions.** For
   any integral Seifert matrix `V : Matrix ι ι ℤ`, we define the double branched cover first
   homology `DoubleCoverHomology V`, its minimum generator count `minGenCount`, and when
   `det(V + Vᵀ) ≠ 0`, the canonical rational linking pairing `seifertLinkingForm` into `ℚ / ℤ`,
   proving congruence invariance and Lickorish's quadratic-residue obstruction to unknotting number
   one (`montesinosLickorish_linkingForm_minGenBound`), with concrete sharpness witnesses including
   `7₄`, a signature-zero `det = -25` obstruction, the trefoil, figure-eight, and `3₁ # 3₁`.

All results are proved in Lean 4 using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace KnotTheory.LatinGordianLieWeight

open Matrix
open scoped ComplexConjugate

/-! ### 1. Gordian Metric on Grid Links, Transpose Mirror Isometry, and Signed Twist Chains -/

/-- Bundled Gordian metric axioms, unknotting-number specialization, and transpose-mirror isometry
for `TauCeti.GridLink.crossingChangeGraph.edist` on `TauCeti.GridLink`. -/
theorem gordianDistance_metricTriangle_mirrorEq (L₁ L₂ L₃ : TauCeti.GridLink) :
    TauCeti.GridLink.crossingChangeGraph.edist L₁ L₁ = 0 ∧
      TauCeti.GridLink.crossingChangeGraph.edist L₁ L₂ =
        TauCeti.GridLink.crossingChangeGraph.edist L₂ L₁ ∧
      TauCeti.GridLink.crossingChangeGraph.edist L₁ L₃ ≤
        TauCeti.GridLink.crossingChangeGraph.edist L₁ L₂ +
          TauCeti.GridLink.crossingChangeGraph.edist L₂ L₃ ∧
      TauCeti.GridLink.crossingChangeGraph.edist L₁ TauCeti.GridLink.unknot =
        L₁.unknottingNumber ∧
      TauCeti.GridLink.crossingChangeGraph.edist L₁.transpose L₂.transpose =
        TauCeti.GridLink.crossingChangeGraph.edist L₁ L₂ :=
  ⟨SimpleGraph.edist_self, SimpleGraph.edist_comm, SimpleGraph.edist_triangle,
    (TauCeti.GridLink.unknottingNumber_def L₁).symm,
    TauCeti.GridLink.crossingChangeGraph_edist_transpose L₁ L₂⟩

/-- Concrete grid-link Gordian distance and transpose-isometry witness linking the `(2, 3)` torus
knot grid to the `(2, 1)` unknot grid in one crossing change. -/
theorem gridLink_gordian_witness :
    ∃ L₁ L₂ : TauCeti.GridLink,
      L₁.IsCrossingChange L₂ ∧ TauCeti.GridLink.crossingChangeGraph.edist L₁ L₂ ≤ 1 ∧
        TauCeti.GridLink.crossingChangeGraph.edist L₁.transpose L₂.transpose =
          TauCeti.GridLink.crossingChangeGraph.edist L₁ L₂ := by
  let L₁ := (TauCeti.GridDiagram.torusLink 1 2).toGridLink
  let L₂ := (TauCeti.GridDiagram.torusLink 1 0).toGridLink
  have hcc : L₁.IsCrossingChange L₂ :=
    TauCeti.GridLink.isCrossingChange_toGridLink_torusLink_one_add_two 0
  exact ⟨L₁, L₂, hcc, hcc.edist_le_one,
    TauCeti.GridLink.crossingChangeGraph_edist_transpose L₁ L₂⟩

/-- Elementary signed rank-1 band-twist or S-equivalence move between real square Seifert
matrices, recording `(u₊, u₋)` twist counts. -/
inductive SignedCrossingStep :
    (Σ n, Matrix (Fin n) (Fin n) ℝ) → (Σ n, Matrix (Fin n) (Fin n) ℝ) → ℕ → ℕ → Prop where
  | posTwist {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
      SignedCrossingStep ⟨n, V⟩ ⟨n, V + Matrix.vecMulVec u u⟩ 1 0
  | negTwist {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
      SignedCrossingStep ⟨n, V⟩ ⟨n, V - Matrix.vecMulVec u u⟩ 0 1
  | congr {n : ℕ} (V P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
      SignedCrossingStep ⟨n, V⟩ ⟨n, P * V * Pᵀ⟩ 0 0
  | enlargeCol {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) :
      SignedCrossingStep ⟨n, V⟩ ⟨n + 2, TauCeti.KnotTheory.enlargeColumnFin V ξ⟩ 0 0
  | enlargeRow {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℝ) :
      SignedCrossingStep ⟨n, V⟩ ⟨n + 2, TauCeti.KnotTheory.enlargeRowFin V η⟩ 0 0

/-- Finite chain of signed rank-1 band twists and S-equivalence moves accumulating `(u₊, u₋)`
positive and negative crossing counts. -/
inductive SignedCrossingChain :
    (Σ n, Matrix (Fin n) (Fin n) ℝ) → (Σ n, Matrix (Fin n) (Fin n) ℝ) → ℕ → ℕ → Prop where
  | refl (A : Σ n, Matrix (Fin n) (Fin n) ℝ) : SignedCrossingChain A A 0 0
  | step {A B C : Σ n, Matrix (Fin n) (Fin n) ℝ} {u₁ d₁ u₂ d₂ : ℕ}
      (hAB : SignedCrossingStep A B u₁ d₁) (hBC : SignedCrossingChain B C u₂ d₂) :
      SignedCrossingChain A C (u₁ + u₂) (d₁ + d₂)
  | revStep {A B C : Σ n, Matrix (Fin n) (Fin n) ℝ} {u₁ d₁ u₂ d₂ : ℕ}
      (hBA : SignedCrossingStep B A u₁ d₁) (hBC : SignedCrossingChain B C u₂ d₂) :
      SignedCrossingChain A C (d₁ + u₂) (u₁ + d₂)

theorem SignedCrossingStep.toChain {A B : Σ n, Matrix (Fin n) (Fin n) ℝ} {u d : ℕ}
    (h : SignedCrossingStep A B u d) : SignedCrossingChain A B u d := by
  simpa using SignedCrossingChain.step h (SignedCrossingChain.refl B)

theorem SignedCrossingChain.trans {A B C : Σ n, Matrix (Fin n) (Fin n) ℝ} {u₁ d₁ u₂ d₂ : ℕ}
    (hAB : SignedCrossingChain A B u₁ d₁) (hBC : SignedCrossingChain B C u₂ d₂) :
    SignedCrossingChain A C (u₁ + u₂) (d₁ + d₂) := by
  induction hAB with
  | refl _ => simpa using hBC
  | step hstep _ ih => simpa [Nat.add_assoc] using SignedCrossingChain.step hstep (ih hBC)
  | revStep hstep _ ih => simpa [Nat.add_assoc] using SignedCrossingChain.revStep hstep (ih hBC)

theorem SignedCrossingChain.symm {A B : Σ n, Matrix (Fin n) (Fin n) ℝ} {u d : ℕ}
    (hAB : SignedCrossingChain A B u d) : SignedCrossingChain B A d u := by
  induction hAB with
  | refl A => exact SignedCrossingChain.refl A
  | @step A' B' C' u₁ d₁ u₂ d₂ hstep _ ih =>
      have hs : SignedCrossingChain B' A' d₁ u₁ := by
        simpa using SignedCrossingChain.revStep hstep (SignedCrossingChain.refl A')
      simpa [Nat.add_comm] using ih.trans hs
  | @revStep A' B' C' u₁ d₁ u₂ d₂ hstep _ ih =>
      have hs : SignedCrossingChain B' A' u₁ d₁ := by
        simpa using SignedCrossingChain.step hstep (SignedCrossingChain.refl A')
      simpa [Nat.add_comm] using ih.trans hs

/-- Extended unsigned rank-1 band-twist distance between real Seifert matrices. -/
noncomputable def bandTwistEdist (A B : Σ n, Matrix (Fin n) (Fin n) ℝ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ u d : ℕ, (u + d : ℕ∞) = k ∧ SignedCrossingChain A B u d}

theorem bandTwistEdist_def (A B : Σ n, Matrix (Fin n) (Fin n) ℝ) :
    bandTwistEdist A B =
      sInf {k : ℕ∞ | ∃ u d : ℕ, (u + d : ℕ∞) = k ∧ SignedCrossingChain A B u d} := by
  rw [bandTwistEdist]

theorem bandTwistEdist_le_add {A B : Σ n, Matrix (Fin n) (Fin n) ℝ} {u d : ℕ}
    (h : SignedCrossingChain A B u d) : bandTwistEdist A B ≤ (u + d : ℕ∞) := by
  rw [bandTwistEdist_def]; exact sInf_le ⟨u, d, rfl, h⟩

@[simp]
theorem bandTwistEdist_self (A : Σ n, Matrix (Fin n) (Fin n) ℝ) : bandTwistEdist A A = 0 :=
  le_antisymm (by simpa using bandTwistEdist_le_add (SignedCrossingChain.refl A)) bot_le

theorem bandTwistEdist_comm (A B : Σ n, Matrix (Fin n) (Fin n) ℝ) :
    bandTwistEdist A B = bandTwistEdist B A := by
  apply le_antisymm <;> refine le_sInf fun k ⟨u, d, hk, h⟩ => ?_ <;>
    simpa [← hk, add_comm] using bandTwistEdist_le_add h.symm

private theorem exists_signedChain_of_bandTwistEdist_ne_top
    {A B : Σ n, Matrix (Fin n) (Fin n) ℝ} (h : bandTwistEdist A B ≠ ⊤) :
    ∃ u d : ℕ, (u + d : ℕ∞) = bandTwistEdist A B ∧ SignedCrossingChain A B u d := by
  classical
  have hne : ∃ n : ℕ, ∃ u d : ℕ, u + d = n ∧ SignedCrossingChain A B u d := by
    by_contra hnone
    apply h
    rw [bandTwistEdist_def]
    refine le_antisymm le_top (le_sInf fun k ⟨u, d, _, hc⟩ => ?_)
    exact absurd ⟨u + d, u, d, rfl, hc⟩ hnone
  let m := Nat.find hne
  rcases Nat.find_spec hne with ⟨u, d, hud, hc⟩
  have hle : (m : ℕ∞) ≤ bandTwistEdist A B := by
    rw [bandTwistEdist_def]
    refine le_sInf fun k ⟨u', d', hk, hc'⟩ => ?_
    rw [← hk]
    exact_mod_cast Nat.find_min' hne ⟨u', d', rfl, hc'⟩
  have hge : bandTwistEdist A B ≤ (m : ℕ∞) := by
    have hle' := bandTwistEdist_le_add hc
    have hcast : (u : ℕ∞) + d = m := by exact_mod_cast hud
    rwa [hcast] at hle'
  refine ⟨u, d, ?_, hc⟩
  rw [le_antisymm hge hle]
  exact_mod_cast hud

theorem bandTwistEdist_triangle (A B C : Σ n, Matrix (Fin n) (Fin n) ℝ) :
    bandTwistEdist A C ≤ bandTwistEdist A B + bandTwistEdist B C := by
  by_cases hAB : bandTwistEdist A B = ⊤
  · simp [hAB]
  by_cases hBC : bandTwistEdist B C = ⊤
  · simp [hBC]
  rcases exists_signedChain_of_bandTwistEdist_ne_top hAB with ⟨u₁, d₁, hd₁, c₁⟩
  rcases exists_signedChain_of_bandTwistEdist_ne_top hBC with ⟨u₂, d₂, hd₂, c₂⟩
  have hle := bandTwistEdist_le_add (c₁.trans c₂)
  rw [← hd₁, ← hd₂]
  have heq : ((u₁ + u₂ : ℕ) : ℕ∞) + ((d₁ + d₂ : ℕ) : ℕ∞) =
      ((u₁ : ℕ∞) + (d₁ : ℕ∞)) + ((u₂ : ℕ∞) + (d₂ : ℕ∞)) := by push_cast; ring
  rwa [heq] at hle

/-! ### 2. Cauchy Eigenvalue Interlacing and Tristram--Levine Crossing Jumps -/

/-- Cauchy eigenvalue interlacing bounds for any principal submatrix embedding `f : κ ↪ ι` of a
Hermitian matrix `A : Matrix ι ι ℂ`. -/
theorem eigenvalues₀_submatrix_interlacing_bounds {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : κ ↪ ι)
    (i : Fin (Fintype.card κ)) :
    (hA.submatrix f).eigenvalues₀ i ≤
        hA.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i) ∧
      hA.eigenvalues₀
        (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
          (i.addNat (Fintype.card ι - Fintype.card κ))) ≤ (hA.submatrix f).eigenvalues₀ i :=
  ⟨hA.eigenvalues₀_submatrix_le f i, hA.eigenvalues₀_le_eigenvalues₀_submatrix f i⟩

/-- Cauchy inertia interlacing for any Hermitian matrix `A : Matrix ι ι ℂ` and any principal
submatrix embedding `f : κ ↪ ι`, bounding positive inertia, negative inertia, and signature. -/
theorem cauchyInertiaInterlacing {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : κ ↪ ι) :
    (hA.submatrix f).posInertia ≤ hA.posInertia ∧
      hA.posInertia ≤ (hA.submatrix f).posInertia + (Fintype.card ι - Fintype.card κ) ∧
      (hA.submatrix f).negInertia ≤ hA.negInertia ∧
      hA.negInertia ≤ (hA.submatrix f).negInertia + (Fintype.card ι - Fintype.card κ) ∧
      |hA.signature - (hA.submatrix f).signature| ≤ (Fintype.card ι - Fintype.card κ : ℤ) := by
  classical
  exact ⟨hA.posInertia_submatrix_le f, hA.posInertia_le_submatrix_add_card_sub f,
    hA.negInertia_submatrix_le f, hA.negInertia_le_submatrix_add_card_sub f,
    hA.abs_signature_sub_submatrix_le f⟩

/-- Passing to a codimension-1 principal submatrix changes the Tristram--Levine signature by at
most `1` at every `ω : ℂ`. -/
theorem abs_tristramLevineSignature_sub_submatrix_le_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι ι ℝ) (f : κ ↪ ι) (hcard : Fintype.card ι = Fintype.card κ + 1) (ω : ℂ) :
    |TauCeti.KnotTheory.tristramLevineSignature V ω -
        TauCeti.KnotTheory.tristramLevineSignature (V.submatrix f f) ω| ≤ 1 := by
  have h := TauCeti.KnotTheory.abs_tristramLevineSignature_sub_submatrix_le V f ω; omega

/-- Two real Seifert matrices are related by a single band-surgery crossing change when they share a
common codimension-1 principal submatrix. -/
def SeifertCrossingRelated {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (V₁ : Matrix ι₁ ι₁ ℝ) (V₂ : Matrix ι₂ ι₂ ℝ) : Prop :=
  ∃ (k : ℕ) (f₁ : Fin k ↪ ι₁) (f₂ : Fin k ↪ ι₂),
    Fintype.card ι₁ = k + 1 ∧ Fintype.card ι₂ = k + 1 ∧
      V₁.submatrix f₁ f₁ = V₂.submatrix f₂ f₂

theorem seifertCrossingRelated_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (V₁ : Matrix ι₁ ι₁ ℝ) (V₂ : Matrix ι₂ ι₂ ℝ) :
    SeifertCrossingRelated V₁ V₂ ↔ ∃ (k : ℕ) (f₁ : Fin k ↪ ι₁) (f₂ : Fin k ↪ ι₂),
      Fintype.card ι₁ = k + 1 ∧ Fintype.card ι₂ = k + 1 ∧
        V₁.submatrix f₁ f₁ = V₂.submatrix f₂ f₂ := by rw [SeifertCrossingRelated]

theorem SeifertCrossingRelated.symm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {V₁ : Matrix ι₁ ι₁ ℝ} {V₂ : Matrix ι₂ ι₂ ℝ} (h : SeifertCrossingRelated V₁ V₂) :
    SeifertCrossingRelated V₂ V₁ := by
  rcases h with ⟨k, f₁, f₂, h₁, h₂, hsub⟩; exact ⟨k, f₂, f₁, h₂, h₁, hsub.symm⟩

theorem seifertCrossingRelated_comm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (V₁ : Matrix ι₁ ι₁ ℝ) (V₂ : Matrix ι₂ ι₂ ℝ) :
    SeifertCrossingRelated V₁ V₂ ↔ SeifertCrossingRelated V₂ V₁ :=
  ⟨SeifertCrossingRelated.symm, SeifertCrossingRelated.symm⟩

theorem SeifertCrossingRelated.of_add_vecMulVec_single {k : ℕ}
    (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (j : Fin (k + 1)) (c : ℝ) :
    SeifertCrossingRelated V (V + c • Matrix.vecMulVec (Pi.single j 1) (Pi.single j 1)) := by
  refine ⟨k, j.succAboveEmb, j.succAboveEmb, Fintype.card_fin _, Fintype.card_fin _, ?_⟩
  ext a b; simp [Matrix.submatrix_apply, Matrix.vecMulVec_apply, Fin.succAbove_ne]

/-- Codimension-1 crossing-jump inequality for `SeifertCrossingRelated` Seifert matrices:
`|σ_ω(V₁) - σ_ω(V₂)| ≤ 2` for every `ω : ℂ`. -/
theorem SeifertCrossingRelated.abs_tristramLevineSignature_sub_le_two {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {V₁ : Matrix ι₁ ι₁ ℝ} {V₂ : Matrix ι₂ ι₂ ℝ}
    (h : SeifertCrossingRelated V₁ V₂) (ω : ℂ) :
    |TauCeti.KnotTheory.tristramLevineSignature V₁ ω -
        TauCeti.KnotTheory.tristramLevineSignature V₂ ω| ≤ 2 := by
  rcases h with ⟨k, f₁, f₂, h₁, h₂, hsub⟩
  have hle1 := abs_tristramLevineSignature_sub_submatrix_le_one V₁ f₁ (by simpa using h₁) ω
  have hle2 := abs_tristramLevineSignature_sub_submatrix_le_one V₂ f₂ (by simpa using h₂) ω
  rw [← hsub] at hle2
  have heq :
      TauCeti.KnotTheory.tristramLevineSignature V₁ ω -
          TauCeti.KnotTheory.tristramLevineSignature V₂ ω =
        (TauCeti.KnotTheory.tristramLevineSignature V₁ ω -
            TauCeti.KnotTheory.tristramLevineSignature (V₁.submatrix f₁ f₁) ω) -
          (TauCeti.KnotTheory.tristramLevineSignature V₂ ω -
            TauCeti.KnotTheory.tristramLevineSignature (V₁.submatrix f₁ f₁) ω) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

/-- Finite sequence of codimension-1 Seifert crossing changes and S-equivalence moves counting
the number of crossing-change steps `d`. -/
inductive SeifertCrossingChain :
    (Σ n, Matrix (Fin n) (Fin n) ℝ) → (Σ n, Matrix (Fin n) (Fin n) ℝ) → ℕ → Prop where
  | refl (A : Σ n, Matrix (Fin n) (Fin n) ℝ) : SeifertCrossingChain A A 0
  | crossing {A B C : Σ n, Matrix (Fin n) (Fin n) ℝ} {d : ℕ}
      (hAB : SeifertCrossingRelated A.2 B.2) (hBC : SeifertCrossingChain B C d) :
      SeifertCrossingChain A C (d + 1)
  | congr {n : ℕ} {C : Σ m, Matrix (Fin m) (Fin m) ℝ} {d : ℕ}
      (V P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det)
      (hBC : SeifertCrossingChain ⟨n, P * V * Pᵀ⟩ C d) :
      SeifertCrossingChain ⟨n, V⟩ C d
  | enlargeCol {n : ℕ} {C : Σ m, Matrix (Fin m) (Fin m) ℝ} {d : ℕ}
      (V : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
      (hBC : SeifertCrossingChain ⟨n + 2, TauCeti.KnotTheory.enlargeColumnFin V ξ⟩ C d) :
      SeifertCrossingChain ⟨n, V⟩ C d
  | enlargeRow {n : ℕ} {C : Σ m, Matrix (Fin m) (Fin m) ℝ} {d : ℕ}
      (V : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℝ)
      (hBC : SeifertCrossingChain ⟨n + 2, TauCeti.KnotTheory.enlargeRowFin V η⟩ C d) :
      SeifertCrossingChain ⟨n, V⟩ C d
  | symmEnlargeCol {n : ℕ} {C : Σ m, Matrix (Fin m) (Fin m) ℝ} {d : ℕ}
      (V : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
      (hBC : SeifertCrossingChain ⟨n, V⟩ C d) :
      SeifertCrossingChain ⟨n + 2, TauCeti.KnotTheory.enlargeColumnFin V ξ⟩ C d
  | symmEnlargeRow {n : ℕ} {C : Σ m, Matrix (Fin m) (Fin m) ℝ} {d : ℕ}
      (V : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℝ)
      (hBC : SeifertCrossingChain ⟨n, V⟩ C d) :
      SeifertCrossingChain ⟨n + 2, TauCeti.KnotTheory.enlargeRowFin V η⟩ C d

theorem SeifertCrossingChain.trans {A B C : Σ n, Matrix (Fin n) (Fin n) ℝ} {d₁ d₂ : ℕ}
    (hAB : SeifertCrossingChain A B d₁) (hBC : SeifertCrossingChain B C d₂) :
    SeifertCrossingChain A C (d₁ + d₂) := by
  induction hAB with
  | refl _ => simpa using hBC
  | crossing hstep _ ih =>
      simpa [Nat.add_assoc, Nat.add_comm] using SeifertCrossingChain.crossing hstep (ih hBC)
  | congr V P hP _ ih => exact SeifertCrossingChain.congr V P hP (ih hBC)
  | enlargeCol V ξ _ ih => exact SeifertCrossingChain.enlargeCol V ξ (ih hBC)
  | enlargeRow V η _ ih => exact SeifertCrossingChain.enlargeRow V η (ih hBC)
  | symmEnlargeCol V ξ _ ih => exact SeifertCrossingChain.symmEnlargeCol V ξ (ih hBC)
  | symmEnlargeRow V η _ ih => exact SeifertCrossingChain.symmEnlargeRow V η (ih hBC)

private theorem tristramLevineSignature_enlargeColumnFin {n : ℕ}
    (V : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (ω : ℂ) :
    TauCeti.KnotTheory.tristramLevineSignature (TauCeti.KnotTheory.enlargeColumnFin V ξ) ω =
      TauCeti.KnotTheory.tristramLevineSignature V ω := by
  rw [TauCeti.KnotTheory.enlargeColumnFin_def,
    TauCeti.KnotTheory.tristramLevineSignature_submatrix_equiv_self finSumFinEquiv,
    TauCeti.KnotTheory.tristramLevineSignature_enlargeColumn]

private theorem tristramLevineSignature_enlargeRowFin {n : ℕ}
    (V : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℝ) (ω : ℂ) :
    TauCeti.KnotTheory.tristramLevineSignature (TauCeti.KnotTheory.enlargeRowFin V η) ω =
      TauCeti.KnotTheory.tristramLevineSignature V ω := by
  rw [TauCeti.KnotTheory.enlargeRowFin_def,
    TauCeti.KnotTheory.tristramLevineSignature_submatrix_equiv_self finSumFinEquiv,
    TauCeti.KnotTheory.tristramLevineSignature_enlargeRow]

theorem SeifertCrossingChain.abs_tristramLevineSignature_sub_le
    {A B : Σ n, Matrix (Fin n) (Fin n) ℝ} {d : ℕ}
    (h : SeifertCrossingChain A B d) (ω : ℂ) :
    |TauCeti.KnotTheory.tristramLevineSignature B.2 ω -
        TauCeti.KnotTheory.tristramLevineSignature A.2 ω| ≤ 2 * (d : ℤ) := by
  induction h with
  | refl _ => simp
  | @crossing A B C d hAB _ ih =>
      have h1 := hAB.symm.abs_tristramLevineSignature_sub_le_two ω
      have heq :
          TauCeti.KnotTheory.tristramLevineSignature C.2 ω -
              TauCeti.KnotTheory.tristramLevineSignature A.2 ω =
            (TauCeti.KnotTheory.tristramLevineSignature C.2 ω -
                TauCeti.KnotTheory.tristramLevineSignature B.2 ω) +
              (TauCeti.KnotTheory.tristramLevineSignature B.2 ω -
                TauCeti.KnotTheory.tristramLevineSignature A.2 ω) := by ring
      calc
        |TauCeti.KnotTheory.tristramLevineSignature C.2 ω -
            TauCeti.KnotTheory.tristramLevineSignature A.2 ω|
            ≤ |TauCeti.KnotTheory.tristramLevineSignature C.2 ω -
                TauCeti.KnotTheory.tristramLevineSignature B.2 ω| +
              |TauCeti.KnotTheory.tristramLevineSignature B.2 ω -
                TauCeti.KnotTheory.tristramLevineSignature A.2 ω| := by
                rw [heq]; exact abs_add_le _ _
        _ ≤ 2 * (d : ℤ) + 2 := add_le_add ih h1
        _ = 2 * ((d + 1 : ℕ) : ℤ) := by push_cast; ring
  | congr V P hP _ ih => simpa [TauCeti.KnotTheory.tristramLevineSignature_congr hP] using ih
  | enlargeCol V ξ _ ih => simpa [tristramLevineSignature_enlargeColumnFin] using ih
  | enlargeRow V η _ ih => simpa [tristramLevineSignature_enlargeRowFin] using ih
  | symmEnlargeCol V ξ _ ih => simpa [tristramLevineSignature_enlargeColumnFin] using ih
  | symmEnlargeRow V η _ ih => simpa [tristramLevineSignature_enlargeRowFin] using ih

/-- Murasugi--Tristram unknotting lower bound: reaching the `0 × 0` unknot Seifert matrix in `d`
steps implies `|σ_ω(V)| ≤ 2 * d` for every `ω : ℂ`. -/
theorem abs_tristramLevineSignature_le_of_seifertCrossingChain_unknot
    {n d : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (h : SeifertCrossingChain ⟨n, V⟩ ⟨0, ![]⟩ d) (ω : ℂ) :
    |TauCeti.KnotTheory.tristramLevineSignature V ω| ≤ 2 * (d : ℤ) := by
  have hzero :
      TauCeti.KnotTheory.tristramLevineSignature (![] : Matrix (Fin 0) (Fin 0) ℝ) ω = 0 := by
    rw [Subsingleton.elim (![] : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ),
      TauCeti.KnotTheory.tristramLevineSignature_zero_matrix]
  simpa [hzero] using h.abs_tristramLevineSignature_sub_le ω

/-- Positive rank-1 band-twist bound on the unit circle `ω : Circle`: adding `u uᵀ` shifts
`σ_ω` by at least `0` and at most `2`. -/
theorem tristramLevineSignature_posRankOneTwist {ι : Type*} [Fintype ι]
    (V : Matrix ι ι ℝ) (u : ι → ℝ) (ω : Circle) :
    0 ≤ TauCeti.KnotTheory.tristramLevineSignature (V + Matrix.vecMulVec u u) ω -
        TauCeti.KnotTheory.tristramLevineSignature V ω ∧
      TauCeti.KnotTheory.tristramLevineSignature (V + Matrix.vecMulVec u u) ω -
          TauCeti.KnotTheory.tristramLevineSignature V ω ≤ 2 := by
  classical
  let c : ℝ := 2 * (1 - (ω : ℂ).re)
  have hc_nonneg : 0 ≤ c := by
    have hre : (ω : ℂ).re ≤ 1 :=
      (abs_le.mp ((Complex.abs_re_le_norm (ω : ℂ)).trans (by rw [Circle.norm_coe]))).2
    dsimp [c]; linarith
  let uC : ι → ℂ := fun i => (u i : ℂ)
  let E : Matrix ι ι ℂ := (c : ℂ) • Matrix.vecMulVec uC uC
  have hE_herm : E.IsHermitian := by
    ext i j
    simp [E, uC, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hform :
      TauCeti.KnotTheory.tristramLevineForm (V + Matrix.vecMulVec u u) ω =
        TauCeti.KnotTheory.tristramLevineForm V ω + E := by
    ext i j
    rw [Matrix.add_apply, TauCeti.KnotTheory.tristramLevineForm_apply,
      TauCeti.KnotTheory.tristramLevineForm_apply]
    have hsum : (1 - (ω : ℂ)) + (1 - starRingEnd ℂ (ω : ℂ)) = (c : ℂ) := by
      apply Complex.ext
      · simp [c]; ring
      · simp [c]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, E, Matrix.smul_apply, smul_eq_mul, uC]
    push_cast
    linear_combination (u i : ℂ) * (u j : ℂ) * hsum
  have hE_rank : E.rank ≤ 1 := by
    let L : Matrix ι (Fin 1) ℂ := Matrix.of fun i _ => (c : ℂ) * uC i
    let R : Matrix (Fin 1) ι ℂ := Matrix.of fun _ j => uC j
    have hLR : E = L * R := by
      ext i j; simp [E, L, R, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]
    rw [hLR]
    exact (Matrix.rank_mul_le_right L R).trans (by simpa using Matrix.rank_le_card_height R)
  have hE_neg : hE_herm.negInertia = 0 := by
    rw [hE_herm.negInertia_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [Finset.mem_filter] at hk
    have hlt : hE_herm.eigenvalues k < 0 := hk.2
    let v : ι → ℂ := (hE_herm.eigenvectorBasis k : ι → ℂ)
    have hmulv : E *ᵥ v = ((c : ℂ) * dotProduct uC v) • uC := by
      ext i
      change ∑ j, ((c : ℂ) * (uC i * uC j)) * v j = ((c : ℂ) * ∑ j, uC j * v j) * uC i
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hconj : dotProduct (star v) uC = star (dotProduct uC v) := by
      simp [dotProduct, star_sum, mul_comm, uC]
    have hdot :
        dotProduct (star v) (E *ᵥ v) =
          (c : ℂ) * (star (dotProduct uC v) * dotProduct uC v) := by
      rw [hmulv, dotProduct_smul, smul_eq_mul, hconj]
      ring
    have hnonneg : 0 ≤ hE_herm.eigenvalues k := by
      rw [hE_herm.eigenvalues_eq k, hdot]
      have hnorm : 0 ≤ (star (dotProduct uC v) * dotProduct uC v).re := by
        simpa [Complex.normSq_apply, mul_comm] using Complex.normSq_nonneg (dotProduct uC v)
      have hre :
          RCLike.re ((c : ℂ) * (star (dotProduct uC v) * dotProduct uC v)) =
            c * (star (dotProduct uC v) * dotProduct uC v).re := by
        simp [RCLike.re_to_complex]
      rw [hre]
      exact mul_nonneg hc_nonneg hnorm
    linarith
  have hA := TauCeti.KnotTheory.isHermitian_tristramLevineForm V ω
  have hsig_bounds := hA.signature_le_signature_add_of_negInertia_eq_zero hE_herm hE_neg
  have hsig_eq :
      TauCeti.KnotTheory.tristramLevineSignature (V + Matrix.vecMulVec u u) ω =
        (hA.add hE_herm).signature := by
    rw [TauCeti.KnotTheory.tristramLevineSignature_def]
    congr 1
  rw [TauCeti.KnotTheory.tristramLevineSignature_def (V := V), hsig_eq]
  have hrankZ : (E.rank : ℤ) ≤ 1 := by exact_mod_cast hE_rank
  exact ⟨hsig_bounds.1, hsig_bounds.2.trans (by linarith)⟩

theorem tristramLevineSignature_negRankOneTwist {ι : Type*} [Fintype ι]
    (V : Matrix ι ι ℝ) (u : ι → ℝ) (ω : Circle) :
    -2 ≤ TauCeti.KnotTheory.tristramLevineSignature (V - Matrix.vecMulVec u u) ω -
        TauCeti.KnotTheory.tristramLevineSignature V ω ∧
      TauCeti.KnotTheory.tristramLevineSignature (V - Matrix.vecMulVec u u) ω -
          TauCeti.KnotTheory.tristramLevineSignature V ω ≤ 0 := by
  have hpos := tristramLevineSignature_posRankOneTwist (V - Matrix.vecMulVec u u) u ω
  rw [sub_add_cancel] at hpos
  omega

theorem SignedCrossingChain.tristramLevineSignature_bounds
    {A B : Σ n, Matrix (Fin n) (Fin n) ℝ} {u d : ℕ}
    (h : SignedCrossingChain A B u d) (ω : Circle) :
    -2 * (d : ℤ) ≤
        TauCeti.KnotTheory.tristramLevineSignature B.2 ω -
          TauCeti.KnotTheory.tristramLevineSignature A.2 ω ∧
      TauCeti.KnotTheory.tristramLevineSignature B.2 ω -
          TauCeti.KnotTheory.tristramLevineSignature A.2 ω ≤ 2 * (u : ℤ) := by
  have hstep : ∀ {X Y : Σ n, Matrix (Fin n) (Fin n) ℝ} {u₀ d₀ : ℕ},
      SignedCrossingStep X Y u₀ d₀ →
        -2 * (d₀ : ℤ) ≤
            TauCeti.KnotTheory.tristramLevineSignature Y.2 ω -
              TauCeti.KnotTheory.tristramLevineSignature X.2 ω ∧
          TauCeti.KnotTheory.tristramLevineSignature Y.2 ω -
              TauCeti.KnotTheory.tristramLevineSignature X.2 ω ≤ 2 * (u₀ : ℤ) := by
    intro X Y u₀ d₀ hs
    cases hs with
    | posTwist V v => simpa using tristramLevineSignature_posRankOneTwist V v ω
    | negTwist V v => simpa using tristramLevineSignature_negRankOneTwist V v ω
    | congr V P hP => simp [TauCeti.KnotTheory.tristramLevineSignature_congr hP]
    | enlargeCol V ξ => simp [tristramLevineSignature_enlargeColumnFin]
    | enlargeRow V η => simp [tristramLevineSignature_enlargeRowFin]
  induction h with
  | refl _ => simp
  | step hAB _ ih => have hs := hstep hAB; push_cast; omega
  | revStep hBA _ ih => have hs := hstep hBA; push_cast; omega

/-- Bundled Tristram--Levine crossing-jump theorem combining single codimension-1 crossing jump,
iterated `SeifertCrossingChain` bound, Murasugi--Tristram unknotting lower bound, and signed
rank-1 band-twist bounds on `Circle`. -/
theorem tristramLevineSignature_crossingJump_leTwo.{u, v} :
    (∀ {ι₁ : Type u} {ι₂ : Type v} [Fintype ι₁] [Fintype ι₂]
        (V₁ : Matrix ι₁ ι₁ ℝ) (V₂ : Matrix ι₂ ι₂ ℝ),
        SeifertCrossingRelated V₁ V₂ → ∀ ω : ℂ,
          |TauCeti.KnotTheory.tristramLevineSignature V₁ ω -
              TauCeti.KnotTheory.tristramLevineSignature V₂ ω| ≤ 2) ∧
      (∀ {A B : Σ n, Matrix (Fin n) (Fin n) ℝ} {d : ℕ},
        SeifertCrossingChain A B d → ∀ ω : ℂ,
          |TauCeti.KnotTheory.tristramLevineSignature B.2 ω -
              TauCeti.KnotTheory.tristramLevineSignature A.2 ω| ≤ 2 * (d : ℤ)) ∧
      (∀ {n d : ℕ} (V : Matrix (Fin n) (Fin n) ℝ),
        SeifertCrossingChain ⟨n, V⟩ ⟨0, ![]⟩ d → ∀ ω : ℂ,
          |TauCeti.KnotTheory.tristramLevineSignature V ω| ≤ 2 * (d : ℤ)) ∧
      (∀ {A B : Σ n, Matrix (Fin n) (Fin n) ℝ} {u d : ℕ},
        SignedCrossingChain A B u d → ∀ ω : Circle,
          -2 * (d : ℤ) ≤
              TauCeti.KnotTheory.tristramLevineSignature B.2 ω -
                TauCeti.KnotTheory.tristramLevineSignature A.2 ω ∧
            TauCeti.KnotTheory.tristramLevineSignature B.2 ω -
                TauCeti.KnotTheory.tristramLevineSignature A.2 ω ≤ 2 * (u : ℤ)) :=
  ⟨fun _ _ h ω => h.abs_tristramLevineSignature_sub_le_two ω,
    fun h ω => h.abs_tristramLevineSignature_sub_le ω,
    fun _ h ω => abs_tristramLevineSignature_le_of_seifertCrossingChain_unknot h ω,
    fun h ω => h.tristramLevineSignature_bounds ω⟩

/-! ### 3. Wendt--Nakanishi Minimum-Generator Bound and Montesinos--Lickorish Linking Form -/

/-- First homology `H₁(Σ₂(K); ℤ)` presented by the symmetrized Seifert matrix `V + Vᵀ`. -/
abbrev DoubleCoverHomology {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) : Type _ :=
  (ι → ℤ) ⧸ LinearMap.range (V + Vᵀ).mulVecLin

/-- Canonical quotient projection from `ι → ℤ` to `DoubleCoverHomology V`. -/
def DoubleCoverHomology.mk {ι : Type*} [Fintype ι] {V : Matrix ι ι ℤ} (x : ι → ℤ) :
    DoubleCoverHomology V :=
  Submodule.Quotient.mk x

theorem DoubleCoverHomology.mk_def {ι : Type*} [Fintype ι] {V : Matrix ι ι ℤ} (x : ι → ℤ) :
    (DoubleCoverHomology.mk x : DoubleCoverHomology V) = Submodule.Quotient.mk x := by
  rw [DoubleCoverHomology.mk]

/-- Predicate asserting that an abelian group `A` is generated by at most `k` elements. -/
def HasGenBound (A : Type*) [AddCommGroup A] (k : ℕ) : Prop :=
  ∃ f : (Fin k → ℤ) →+ A, Function.Surjective f

theorem hasGenBound_iff (A : Type*) [AddCommGroup A] (k : ℕ) :
    HasGenBound A k ↔ ∃ f : (Fin k → ℤ) →+ A, Function.Surjective f := by rw [HasGenBound]

/-- Minimum number of generators `μ(A)` of a finitely generated abelian group `A`. -/
noncomputable def minGenCount (A : Type*) [AddCommGroup A] : ℕ := sInf {k : ℕ | HasGenBound A k}

theorem minGenCount_def (A : Type*) [AddCommGroup A] :
    minGenCount A = sInf {k : ℕ | HasGenBound A k} := by rw [minGenCount]

theorem minGenCount_le_of_hasGenBound {A : Type*} [AddCommGroup A] {k : ℕ}
    (h : HasGenBound A k) : minGenCount A ≤ k := by rw [minGenCount_def]; exact Nat.sInf_le h

theorem hasGenBound_minGenCount {A : Type*} [AddCommGroup A] {k : ℕ} (h : HasGenBound A k) :
    HasGenBound A (minGenCount A) := by
  rw [minGenCount_def]; exact Nat.sInf_mem (⟨k, h⟩ : {n | HasGenBound A n}.Nonempty)

theorem hasGenBound_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (k : ℕ) : HasGenBound A k ↔ HasGenBound B k := by
  constructor <;> rintro ⟨f, hf⟩
  · exact ⟨e.toAddMonoidHom.comp f, e.surjective.comp hf⟩
  · exact ⟨e.symm.toAddMonoidHom.comp f, e.symm.surjective.comp hf⟩

theorem minGenCount_eq_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : minGenCount A = minGenCount B := by
  simp only [minGenCount_def, hasGenBound_congr e]

theorem hasGenBound_doubleCoverHomology {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    HasGenBound (DoubleCoverHomology V) (Fintype.card ι) := by
  let σ := Fintype.equivFin ι
  let e : (Fin (Fintype.card ι) → ℤ) ≃+ (ι → ℤ) :=
    { toFun := fun x i => x (σ i), invFun := fun y j => y (σ.symm j)
      left_inv := fun x => by ext j; simp, right_inv := fun y => by ext i; simp
      map_add' := fun _ _ => rfl }
  let q : (ι → ℤ) →+ DoubleCoverHomology V :=
    (LinearMap.range (V + Vᵀ).mulVecLin).mkQ.toAddMonoidHom
  exact ⟨q.comp e.toAddMonoidHom, (Submodule.Quotient.mk_surjective _).comp e.surjective⟩

/-- Wendt--Nakanishi generator bound: any `u × u` integer surgery presentation of
`DoubleCoverHomology V` implies `HasGenBound (DoubleCoverHomology V) u`. -/
theorem hasGenBound_of_surgeryPresentation {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    {u : ℕ} (M : Matrix (Fin u) (Fin u) ℤ)
    (e : DoubleCoverHomology V ≃+ (Fin u → ℤ) ⧸ LinearMap.range M.mulVecLin) :
    HasGenBound (DoubleCoverHomology V) u := by
  rw [hasGenBound_congr e]
  exact ⟨(LinearMap.range M.mulVecLin).mkQ.toAddMonoidHom, Submodule.Quotient.mk_surjective _⟩

/-- Wendt--Nakanishi minimum-generator bound: any `u × u` integer surgery presentation of
`DoubleCoverHomology V` satisfies `minGenCount (DoubleCoverHomology V) ≤ u`. -/
theorem minGenCount_le_of_surgeryPresentation {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    {u : ℕ} (M : Matrix (Fin u) (Fin u) ℤ)
    (e : DoubleCoverHomology V ≃+ (Fin u → ℤ) ⧸ LinearMap.range M.mulVecLin) :
    minGenCount (DoubleCoverHomology V) ≤ u :=
  minGenCount_le_of_hasGenBound (hasGenBound_of_surgeryPresentation V M e)

private def castRatVec {ι : Type*} (x : ι → ℤ) : ι → ℚ := fun i => (x i : ℚ)

private def castRatMat {ι : Type*} (M : Matrix ι ι ℤ) : Matrix ι ι ℚ := M.map (Int.castRingHom ℚ)

private theorem castRatVec_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) (x : ι → ℤ) :
    castRatVec (M *ᵥ x) = castRatMat M *ᵥ castRatVec x := by
  ext i; simp [castRatVec, castRatMat, Matrix.mulVec, dotProduct]

private theorem isUnit_det_castRatMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) : IsUnit (castRatMat M).det := by
  have hdet : (castRatMat M).det = (M.det : ℚ) := ((Int.castRingHom ℚ).map_det M).symm
  rw [hdet, isUnit_iff_ne_zero]; exact_mod_cast hM

private theorem dotProduct_castRatVec_mem_zmultiples {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    (dotProduct (castRatVec x) (castRatVec y) : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ) :=
  ⟨∑ i, x i * y i, by simp [castRatVec, dotProduct]⟩

private noncomputable def rawLinking {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (x y : ι → ℤ) : ℚ :=
  dotProduct (castRatVec x) ((castRatMat (V + Vᵀ))⁻¹ *ᵥ castRatVec y)

private theorem rawLinking_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (x y : ι → ℤ) : rawLinking V x y = rawLinking V y x := by
  have hS : (castRatMat (V + Vᵀ))ᵀ = castRatMat (V + Vᵀ) := by
    simp only [castRatMat, ← Matrix.transpose_map]; congr 1; ext i j; simp [add_comm]
  have hinvT : ((castRatMat (V + Vᵀ))⁻¹)ᵀ = (castRatMat (V + Vᵀ))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS]
  calc rawLinking V x y = dotProduct ((castRatMat (V + Vᵀ))⁻¹ *ᵥ castRatVec y) (castRatVec x) :=
        dotProduct_comm _ _
    _ = dotProduct (castRatVec y) (((castRatMat (V + Vᵀ))⁻¹)ᵀ *ᵥ castRatVec x) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = rawLinking V y x := by rw [hinvT]; rfl

private theorem rawLinking_sub_mem_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) (x y₁ y₂ : ι → ℤ)
    (hy : y₁ - y₂ ∈ LinearMap.range (V + Vᵀ).mulVecLin) :
    ((rawLinking V x y₁ : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = (rawLinking V x y₂ : ℚ) := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  rcases hy with ⟨v, hv⟩
  have hSℚ : IsUnit (castRatMat (V + Vᵀ)).det := isUnit_det_castRatMat hdet
  have hv' : castRatVec y₁ - castRatVec y₂ = castRatMat (V + Vᵀ) *ᵥ castRatVec v := by
    have hv1 : y₁ - y₂ = (V + Vᵀ) *ᵥ v := hv.symm
    ext i; have hi := congrFun hv1 i
    simp only [castRatVec, castRatMat, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Int.coe_castRingHom] at hi ⊢
    exact_mod_cast hi
  have hdiff : rawLinking V x y₁ - rawLinking V x y₂ =
    dotProduct (castRatVec x) (castRatVec v) := by
    calc rawLinking V x y₁ - rawLinking V x y₂
          = dotProduct (castRatVec x) ((castRatMat (V +
            Vᵀ))⁻¹ *ᵥ (castRatVec y₁ - castRatVec y₂)) := by
            simp only [rawLinking, Matrix.mulVec_sub, dotProduct_sub]
      _ = dotProduct (castRatVec x)
            (((castRatMat (V + Vᵀ))⁻¹ * castRatMat (V + Vᵀ)) *ᵥ castRatVec v) := by
            rw [hv', Matrix.mulVec_mulVec]
      _ = dotProduct (castRatVec x) (castRatVec v) := by
            rw [Matrix.nonsing_inv_mul _ hSℚ, Matrix.one_mulVec]
  rw [hdiff]; exact dotProduct_castRatVec_mem_zmultiples x v

/-- Canonical symmetric bilinear linking form `lk : H₁(Σ₂(K)) × H₁(Σ₂(K)) → ℚ / ℤ` associated to a
nonsingular integral Seifert matrix `V`. -/
noncomputable def seifertLinkingForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) :
    DoubleCoverHomology V → DoubleCoverHomology V → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  Quotient.lift₂ (fun x y => ((rawLinking V x y : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))
    (by
      intro x₁ y₁ x₂ y₂ hx hy
      have hx' := (Submodule.Quotient.eq (LinearMap.range (V +
        Vᵀ).mulVecLin)).mp (Quotient.sound hx)
      have hy' := (Submodule.Quotient.eq (LinearMap.range (V +
        Vᵀ).mulVecLin)).mp (Quotient.sound hy)
      refine (rawLinking_sub_mem_right V hdet x₁ y₁ y₂ hy').trans ?_
      rw [rawLinking_symm V x₁ y₂, rawLinking_symm V x₂ y₂]
      exact rawLinking_sub_mem_right V hdet y₂ x₁ x₂ hx')

@[simp]
theorem seifertLinkingForm_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) (x y : ι → ℤ) :
    seifertLinkingForm V hdet (DoubleCoverHomology.mk x) (DoubleCoverHomology.mk y) =
      ((dotProduct (fun i => (x i : ℚ))
          (((V + Vᵀ).map (Int.castRingHom ℚ))⁻¹ *ᵥ fun i => (y i : ℚ)) : ℚ) :
        ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  rw [seifertLinkingForm, DoubleCoverHomology.mk_def]; rfl

theorem seifertLinkingForm_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) (a b : DoubleCoverHomology V) :
    seifertLinkingForm V hdet a b = seifertLinkingForm V hdet b a := by
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  exact congrArg QuotientAddGroup.mk (rawLinking_symm V x y)

theorem seifertLinkingForm_add_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) (a₁ a₂ b : DoubleCoverHomology V) :
    seifertLinkingForm V hdet (a₁ + a₂) b =
      seifertLinkingForm V hdet a₁ b + seifertLinkingForm V hdet a₂ b := by
  induction a₁ using Quotient.inductionOn with | _ x₁ =>
  induction a₂ using Quotient.inductionOn with | _ x₂ =>
  induction b using Quotient.inductionOn with | _ y =>
  change ((rawLinking V (x₁ + x₂) y : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) =
    (rawLinking V x₁ y : ℚ) + (rawLinking V x₂ y : ℚ)
  rw [← QuotientAddGroup.mk_add]; congr 1
  have hx : castRatVec (x₁ + x₂) = castRatVec x₁ + castRatVec x₂ := by ext i; simp [castRatVec]
  simp only [rawLinking, hx, add_dotProduct]

theorem seifertLinkingForm_add_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) (a b₁ b₂ : DoubleCoverHomology V) :
    seifertLinkingForm V hdet a (b₁ + b₂) =
      seifertLinkingForm V hdet a b₁ + seifertLinkingForm V hdet a b₂ := by
  rw [seifertLinkingForm_symm, seifertLinkingForm_add_left,
    seifertLinkingForm_symm V hdet b₁ a, seifertLinkingForm_symm V hdet b₂ a]

@[simp]
theorem seifertLinkingForm_zero_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) (b : DoubleCoverHomology V) :
    seifertLinkingForm V hdet 0 b = 0 := by
  have h := seifertLinkingForm_add_left V hdet 0 0 b; rw [zero_add] at h
  have h' : seifertLinkingForm V hdet 0 b + 0 =
      seifertLinkingForm V hdet 0 b + seifertLinkingForm V hdet 0 b := by simpa using h
  exact (add_left_cancel h').symm

@[simp]
theorem seifertLinkingForm_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) (a : DoubleCoverHomology V) :
    seifertLinkingForm V hdet a 0 = 0 := by
  rw [seifertLinkingForm_symm, seifertLinkingForm_zero_left]

theorem seifertLinkingForm_zsmul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) (k : ℤ) (a b : DoubleCoverHomology V) :
    seifertLinkingForm V hdet (k • a) b = k • seifertLinkingForm V hdet a b := by
  let φ : DoubleCoverHomology V →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
    { toFun := fun x => seifertLinkingForm V hdet x b
      map_zero' := seifertLinkingForm_zero_left V hdet b
      map_add' := fun x y => seifertLinkingForm_add_left V hdet x y b }
  exact φ.map_zsmul k a

theorem seifertLinkingForm_zsmul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) (k : ℤ) (a b : DoubleCoverHomology V) :
    seifertLinkingForm V hdet a (k • b) = k • seifertLinkingForm V hdet a b := by
  rw [seifertLinkingForm_symm, seifertLinkingForm_zsmul_left, seifertLinkingForm_symm]

theorem det_add_transpose_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℤ} (hP : IsUnit P.det) (V : Matrix ι ι ℤ) :
    (P * V * Pᵀ + (P * V * Pᵀ)ᵀ).det ≠ 0 ↔ (V + Vᵀ).det ≠ 0 := by
  have heq : P * V * Pᵀ + (P * V * Pᵀ)ᵀ = P * (V + Vᵀ) * Pᵀ := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases Int.isUnit_iff.mp hP with h1 | h1 <;> simp [h1]

/-- Unimodular congruence `V ↦ P * V * Pᵀ` induces an additive isomorphism on double branched cover
homology via `[x] ↦ [P *ᵥ x]`. -/
noncomputable def doubleCoverHomologyCongrEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℤ} (hP : IsUnit P.det) (V : Matrix ι ι ℤ) :
    DoubleCoverHomology V ≃+ DoubleCoverHomology (P * V * Pᵀ) :=
  let Pinv : Matrix ι ι ℤ := P⁻¹
  have hPPinv : P * Pinv = 1 := Matrix.mul_nonsing_inv P hP
  have hPinvP : Pinv * P = 1 := Matrix.nonsing_inv_mul P hP
  have hcongr : P * V * Pᵀ + (P * V * Pᵀ)ᵀ = P * (V + Vᵀ) * Pᵀ := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have hPinvT : Pᵀ * Pinvᵀ = 1 := by rw [← Matrix.transpose_mul, hPinvP, Matrix.transpose_one]
  let fwd : (ι → ℤ) →+ DoubleCoverHomology (P * V * Pᵀ) :=
    ((LinearMap.range (P * V * Pᵀ + (P * V * Pᵀ)ᵀ).mulVecLin).mkQ.comp P.mulVecLin).toAddMonoidHom
  let toFun : DoubleCoverHomology V →+ DoubleCoverHomology (P * V * Pᵀ) :=
    QuotientAddGroup.lift (LinearMap.range (V + Vᵀ).mulVecLin).toAddSubgroup fwd (by
      rintro x ⟨v, rfl⟩
      change Submodule.Quotient.mk (P *ᵥ ((V + Vᵀ) *ᵥ v)) = 0
      rw [Submodule.Quotient.mk_eq_zero]; refine ⟨Pinvᵀ *ᵥ v, ?_⟩
      change (P * V * Pᵀ + (P * V * Pᵀ)ᵀ) *ᵥ (Pinvᵀ *ᵥ v) = P *ᵥ ((V + Vᵀ) *ᵥ v)
      rw [hcongr, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hPinvT, Matrix.mul_one,
        ← Matrix.mulVec_mulVec])
  AddEquiv.ofBijective toFun
    ⟨(injective_iff_map_eq_zero toFun).mpr fun a ha => by
        induction a using Quotient.inductionOn with | _ x =>
        change Submodule.Quotient.mk (P *ᵥ x) = 0 at ha; rw [Submodule.Quotient.mk_eq_zero] at ha
        rcases ha with ⟨w, hw⟩; change Submodule.Quotient.mk x =
          0; rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨Pᵀ *ᵥ w, ?_⟩
        have hw' : P *ᵥ ((V + Vᵀ) *ᵥ (Pᵀ *ᵥ w)) = P *ᵥ x := by
          calc P *ᵥ ((V + Vᵀ) *ᵥ (Pᵀ *ᵥ w)) = (P * (V + Vᵀ) * Pᵀ) *ᵥ w := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = (P * V * Pᵀ + (P * V * Pᵀ)ᵀ) *ᵥ w := by rw [← hcongr]
            _ = P *ᵥ x := hw
        calc (V + Vᵀ) *ᵥ (Pᵀ *ᵥ w) = (Pinv * P) *ᵥ ((V + Vᵀ) *ᵥ (Pᵀ *ᵥ w)) := by
              rw [hPinvP, Matrix.one_mulVec]
          _ = Pinv *ᵥ (P *ᵥ ((V + Vᵀ) *ᵥ (Pᵀ *ᵥ w))) := by rw [← Matrix.mulVec_mulVec]
          _ = Pinv *ᵥ (P *ᵥ x) := congrArg (Pinv *ᵥ ·) hw'
          _ = (Pinv * P) *ᵥ x := by rw [Matrix.mulVec_mulVec]
          _ = x := by rw [hPinvP, Matrix.one_mulVec],
      fun b => by
        induction b using Quotient.inductionOn with | _ y =>
        refine ⟨Submodule.Quotient.mk (Pinv *ᵥ y), ?_⟩
        change Submodule.Quotient.mk (P *ᵥ (Pinv *ᵥ y)) = Submodule.Quotient.mk y
        rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]⟩

@[simp]
theorem doubleCoverHomologyCongrEquiv_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℤ} (hP : IsUnit P.det) (V : Matrix ι ι ℤ) (x : ι → ℤ) :
    doubleCoverHomologyCongrEquiv hP V (DoubleCoverHomology.mk x) =
      DoubleCoverHomology.mk (P *ᵥ x) := by
  rw [doubleCoverHomologyCongrEquiv, DoubleCoverHomology.mk_def]; rfl

/-- Unimodular congruence `V ↦ P * V * Pᵀ` preserves the canonical linking form. -/
theorem seifertLinkingForm_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℤ} (hP : IsUnit P.det) (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0)
    (a b : DoubleCoverHomology V) :
    seifertLinkingForm (P * V * Pᵀ) ((det_add_transpose_congr hP V).mpr hdet)
        (doubleCoverHomologyCongrEquiv hP V a) (doubleCoverHomologyCongrEquiv hP V b) =
      seifertLinkingForm V hdet a b := by
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  change seifertLinkingForm (P * V * Pᵀ) _
      (doubleCoverHomologyCongrEquiv hP V (DoubleCoverHomology.mk x))
      (doubleCoverHomologyCongrEquiv hP V (DoubleCoverHomology.mk y)) =
    seifertLinkingForm V hdet (DoubleCoverHomology.mk x) (DoubleCoverHomology.mk y)
  rw [doubleCoverHomologyCongrEquiv_mk, doubleCoverHomologyCongrEquiv_mk,
    seifertLinkingForm_mk, seifertLinkingForm_mk]
  congr 1
  let Pℚ := castRatMat P; let Sℚ := castRatMat (V + Vᵀ)
  have hPℚ : IsUnit Pℚ.det := isUnit_det_castRatMat (IsUnit.ne_zero hP)
  have hmap_sum : castRatMat (P * V * Pᵀ + (P * V * Pᵀ)ᵀ) = Pℚ * Sℚ * Pℚᵀ := by
    have heq : P * V * Pᵀ + (P * V * Pᵀ)ᵀ = P * (V + Vᵀ) * Pᵀ := by
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    simp only [castRatMat, heq, Matrix.map_mul, Matrix.transpose_map, Pℚ, Sℚ]
  have hinv : (Pℚ * Sℚ * Pℚᵀ)⁻¹ = Pℚᵀ⁻¹ * Sℚ⁻¹ * Pℚ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hxℚ : castRatVec (P *ᵥ x) = Pℚ *ᵥ castRatVec x := castRatVec_mulVec P x
  have hyℚ : castRatVec (P *ᵥ y) = Pℚ *ᵥ castRatVec y := castRatVec_mulVec P y
  change dotProduct (castRatVec (P *ᵥ x)) ((castRatMat (P * V * Pᵀ + (P * V * Pᵀ)ᵀ))⁻¹ *ᵥ
      castRatVec (P *ᵥ y)) = dotProduct (castRatVec x) (Sℚ⁻¹ *ᵥ castRatVec y)
  rw [hmap_sum, hinv, hxℚ, hyℚ]
  calc dotProduct (Pℚ *ᵥ castRatVec x) ((Pℚᵀ⁻¹ * Sℚ⁻¹ * Pℚ⁻¹) *ᵥ (Pℚ *ᵥ castRatVec y))
        = dotProduct (Pℚ *ᵥ castRatVec x)
            (Pℚᵀ⁻¹ *ᵥ (Sℚ⁻¹ *ᵥ ((Pℚ⁻¹ * Pℚ) *ᵥ castRatVec y))) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = dotProduct (Pℚ *ᵥ castRatVec x) (Pℚᵀ⁻¹ *ᵥ (Sℚ⁻¹ *ᵥ castRatVec y)) := by
          rw [Matrix.nonsing_inv_mul _ hPℚ, Matrix.one_mulVec]
    _ = dotProduct ((Pℚᵀ⁻¹)ᵀ *ᵥ (Pℚ *ᵥ castRatVec x)) (Sℚ⁻¹ *ᵥ castRatVec y) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = dotProduct (castRatVec x) (Sℚ⁻¹ *ᵥ castRatVec y) := by
          rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ hPℚ, Matrix.one_mulVec]

/-- Montesinos--Lickorish `u = 1` linking-form condition: `H₁(Σ₂(K); ℤ)` is cyclic generated by an
element `g` (`AddSubgroup.zmultiples g = ⊤`) of self-linking `± 2 / |det(V + Vᵀ)|` in `ℚ / ℤ`. -/
def HasLickorishUnknottingOneForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) : Prop :=
  ∃ g : DoubleCoverHomology V, AddSubgroup.zmultiples g = ⊤ ∧
    (seifertLinkingForm V hdet g g =
        ((2 / ((V + Vᵀ).det.natAbs : ℚ) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ∨
      seifertLinkingForm V hdet g g =
        ((-2 / ((V + Vᵀ).det.natAbs : ℚ) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))

theorem hasLickorishUnknottingOneForm_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) :
    HasLickorishUnknottingOneForm V hdet ↔
      ∃ g : DoubleCoverHomology V, AddSubgroup.zmultiples g = ⊤ ∧
      (seifertLinkingForm V hdet g g =
          ((2 / ((V + Vᵀ).det.natAbs : ℚ) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ∨
        seifertLinkingForm V hdet g g =
          ((-2 / ((V + Vᵀ).det.natAbs : ℚ) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) := by
  rw [HasLickorishUnknottingOneForm]

theorem hasLickorishUnknottingOneForm_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℤ} (hP : IsUnit P.det) (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0) :
    HasLickorishUnknottingOneForm (P * V * Pᵀ) ((det_add_transpose_congr hP V).mpr hdet) ↔
      HasLickorishUnknottingOneForm V hdet := by
  let e := doubleCoverHomologyCongrEquiv hP V
  have hdetAbs : (P * V * Pᵀ + (P * V * Pᵀ)ᵀ).det.natAbs = (V + Vᵀ).det.natAbs := by
    have heq : P * V * Pᵀ + (P * V * Pᵀ)ᵀ = P * (V + Vᵀ) * Pᵀ := by
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rcases Int.isUnit_iff.mp hP with h1 | h1 <;> simp [h1]
  constructor
  · rintro ⟨g', hg', hlk'⟩; refine ⟨e.symm g', ?_, ?_⟩
    · rw [eq_top_iff]; intro a _
      have ha : e a ∈ AddSubgroup.zmultiples g' := by rw [hg']; trivial
      rcases ha with ⟨k, hk⟩; exact ⟨k, by apply e.injective; simpa [e, map_zsmul] using hk⟩
    · rw [← seifertLinkingForm_congr hP V hdet (e.symm g') (e.symm g'), e.apply_symm_apply,
        ← hdetAbs]
      exact hlk'
  · rintro ⟨g, hg, hlk⟩; refine ⟨e g, ?_, ?_⟩
    · rw [eq_top_iff]; intro a' _
      have ha : e.symm a' ∈ AddSubgroup.zmultiples g := by rw [hg]; trivial
      rcases ha with ⟨k, hk⟩; exact ⟨k, by apply e.symm.injective; simpa [e, map_zsmul] using hk⟩
    · rw [seifertLinkingForm_congr hP V hdet g g, hdetAbs]; exact hlk

/-- Lickorish's quadratic-residue obstruction to unknotting number `1`: if `e` generates cyclic
homology of order `p = |det(V + Vᵀ)|` with `lk(e, e) = a / p` and `HasLickorishUnknottingOneForm`
holds, then `a * k² ≡ ±2 (mod p)` has a solution `k : ZMod p`. -/
theorem exists_zmod_sq_eq_two_or_neg_two_of_hasLickorishUnknottingOneForm
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0)
    (e : DoubleCoverHomology V) (he : AddSubgroup.zmultiples e = ⊤) (a : ℤ)
    (ha : seifertLinkingForm V hdet e e =
      (((a : ℚ) / ((V + Vᵀ).det.natAbs : ℚ) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))
    (hL : HasLickorishUnknottingOneForm V hdet) :
    ∃ k : ZMod (V + Vᵀ).det.natAbs, (a : ZMod (V + Vᵀ).det.natAbs) * k ^ 2 = 2 ∨
      (a : ZMod (V + Vᵀ).det.natAbs) * k ^ 2 = -2 := by
  let p : ℕ := (V + Vᵀ).det.natAbs
  have hp_ne : p ≠ 0 := Int.natAbs_ne_zero.mpr hdet
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  rcases hL with ⟨g, _, hlk⟩
  have hg : g ∈ AddSubgroup.zmultiples e := by rw [he]; trivial
  rcases hg with ⟨k₀, rfl⟩
  have hgg : seifertLinkingForm V hdet (k₀ • e) (k₀ • e) =
      ((((k₀ ^ 2 * a : ℤ) : ℚ) / (p : ℚ) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
    rw [seifertLinkingForm_zsmul_left, seifertLinkingForm_zsmul_right, ha, ← mul_smul,
      ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    congr 1; push_cast; ring
  have hmod : ∀ b : ℤ,
      ((((k₀ ^ 2 * a : ℤ) : ℚ) / (p : ℚ) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) =
          (((b : ℚ) / (p : ℚ) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) →
        (a : ZMod p) * (k₀ : ZMod p) ^ 2 = ((b : ℤ) : ZMod p) := by
    intro b hEq; rw [QuotientAddGroup.eq_iff_sub_mem] at hEq; rcases hEq with ⟨m, hm⟩
    have hm' : (k₀ ^ 2 * a : ℚ) / (p : ℚ) - (b : ℚ) / (p : ℚ) = (m : ℚ) := by
      simpa [zsmul_eq_mul] using hm.symm
    have hZ : ((k₀ ^ 2 * a : ℤ) : ℚ) - (b : ℚ) = ((m * (p : ℤ) : ℤ) : ℚ) := by
      field_simp [hpQ] at hm'; push_cast; linarith
    have hZ' : k₀ ^ 2 * a - b = m * (p : ℤ) := by exact_mod_cast hZ
    have hmodp : ((k₀ ^ 2 * a : ℤ) : ZMod p) = (b : ZMod p) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact ⟨-m, by linarith⟩
    simpa [mul_comm, mul_assoc, mul_left_comm] using hmodp
  rw [hgg] at hlk; refine ⟨(k₀ : ZMod p), ?_⟩
  rcases hlk with h2 | hneg2
  · exact Or.inl (by simpa using hmod 2 (by simpa [p] using h2))
  · exact Or.inr (by simpa using hmod (-2) (by simpa [p, neg_div] using hneg2))

/-- Bundled Wendt--Nakanishi minimum-generator bound and Montesinos--Lickorish `u = 1`
linking-form obstruction. -/
theorem montesinosLickorish_linkingForm_minGenBound.{u, v} :
    (∀ {ι : Type u} [Fintype ι] (V : Matrix ι ι ℤ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ),
        (DoubleCoverHomology V ≃+ (Fin k → ℤ) ⧸ LinearMap.range M.mulVecLin) →
        minGenCount (DoubleCoverHomology V) ≤ k) ∧
      (∀ {ι : Type v} [Fintype ι] [DecidableEq ι]
          (V : Matrix ι ι ℤ) (hdet : (V + Vᵀ).det ≠ 0)
          (e : DoubleCoverHomology V),
          AddSubgroup.zmultiples e = ⊤ →
          ∀ a : ℤ,
            seifertLinkingForm V hdet e e =
              (((a : ℚ) / ((V + Vᵀ).det.natAbs : ℚ) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) →
            HasLickorishUnknottingOneForm V hdet →
            ∃ k : ZMod (V + Vᵀ).det.natAbs,
              (a : ZMod (V + Vᵀ).det.natAbs) * k ^ 2 = 2 ∨
                (a : ZMod (V + Vᵀ).det.natAbs) * k ^ 2 = -2) :=
  ⟨fun V _ M e => minGenCount_le_of_surgeryPresentation V M e,
    fun V hdet e he a ha hL =>
      exists_zmod_sq_eq_two_or_neg_two_of_hasLickorishUnknottingOneForm V hdet e he a ha hL⟩

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

private theorem upperOne_knot_det (a b : ℤ) :
    ((!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ) -
      (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).det = 1 := by
  rw [Matrix.det_fin_two]; simp

private theorem add_transpose_upperOne (a b : ℤ) :
    (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ) +
      (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = !![2 * a, 1; 1, 2 * b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [two_mul]

private theorem det_add_transpose_upperOne (a b : ℤ) :
    ((!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ) +
      (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).det = 4 * a * b - 1 := by
  rw [add_transpose_upperOne, Matrix.det_fin_two]; simp; ring

private noncomputable def doubleCoverHomology_upperOne_equiv (a b : ℤ) :
    DoubleCoverHomology (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ) ≃+
      ZMod (4 * a * b - 1).natAbs := by
  let V : Matrix (Fin 2) (Fin 2) ℤ := !![a, 1; 0, b]
  let S : Matrix (Fin 2) (Fin 2) ℤ := !![2 * a, 1; 1, 2 * b]
  have hS : V + Vᵀ = S := add_transpose_upperOne a b
  let d : ℤ := 4 * a * b - 1
  let p : ℕ := d.natAbs
  let q : (Fin 2 → ℤ) →+ ZMod p :=
    { toFun := fun x => ((x 0 - 2 * a * x 1 : ℤ) : ZMod p), map_zero' := by simp
      map_add' := fun x y => by simp only [Pi.add_apply]; push_cast; ring }
  have hker_fwd : ∀ x ∈ (LinearMap.range (V + Vᵀ).mulVecLin).toAddSubgroup, q x = 0 := by
    rintro x ⟨v, rfl⟩; rw [hS]
    change (((S *ᵥ v) 0 - 2 * a * (S *ᵥ v) 1 : ℤ) : ZMod p) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hv0 : (S *ᵥ v) 0 = 2 * a * v 0 + v 1 := by
      simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : (S *ᵥ v) 1 = v 0 + 2 * b * v 1 := by
      simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv0, hv1]; dsimp [p, d]; rw [Int.natAbs_dvd]; exact ⟨-(v 1), by ring⟩
  let toFun : DoubleCoverHomology V →+ ZMod p :=
    QuotientAddGroup.lift (LinearMap.range (V + Vᵀ).mulVecLin).toAddSubgroup q hker_fwd
  refine AddEquiv.ofBijective toFun ⟨(injective_iff_map_eq_zero toFun).mpr fun z hz => ?_,
    fun w => ?_⟩
  · induction z using Quotient.inductionOn with | _ x =>
    change q x = 0 at hz; change Submodule.Quotient.mk x = 0
    rw [Submodule.Quotient.mk_eq_zero, hS]
    have hdvd : (p : ℤ) ∣ x 0 - 2 * a * x 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    dsimp [p] at hdvd; rw [Int.natAbs_dvd] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have hx0 : x 0 = 2 * a * x 1 + (4 * a * b - 1) * k := by dsimp [d] at hk; linarith
    refine ⟨![x 1 + 2 * b * k, -k], ?_⟩; ext i; fin_cases i
    · change (S *ᵥ ![x 1 + 2 * b * k, -k]) 0 = x 0
      rw [hx0]; simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · change (S *ᵥ ![x 1 + 2 * b * k, -k]) 1 = x 1
      simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · obtain ⟨m, rfl⟩ := ZMod.intCast_surjective w
    exact ⟨Submodule.Quotient.mk ![m, 0], by change q ![m, 0] = (m : ZMod p); simp [q]⟩

private theorem doubleCoverHomology_upperOne_equiv_e0 (a b : ℤ) :
    doubleCoverHomology_upperOne_equiv a b (DoubleCoverHomology.mk ![1, 0]) =
      (1 : ZMod (4 * a * b - 1).natAbs) := by
  rw [DoubleCoverHomology.mk_def, doubleCoverHomology_upperOne_equiv]
  change ((((![1, 0] : Fin 2 → ℤ) 0 - 2 * a * (![1, 0] : Fin 2 → ℤ) 1 : ℤ) :
    ZMod (4 * a * b - 1).natAbs)) = 1; simp

private theorem inv_symm_upperOne (a b : ℤ) (hd : 4 * a * b - 1 ≠ 0) :
    (((!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ) +
        (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).map (Int.castRingHom ℚ))⁻¹ =
      !![(2 * (b : ℚ)) / (4 * a * b - 1), -1 / (4 * a * b - 1);
          -1 / (4 * a * b - 1), (2 * (a : ℚ)) / (4 * a * b - 1)] := by
  rw [add_transpose_upperOne]
  have hdℚ : (4 * (a : ℚ) * b - 1) ≠ 0 := by exact_mod_cast hd
  let B : Matrix (Fin 2) (Fin 2) ℚ := !![2 * (b : ℚ), -1; -1, 2 * (a : ℚ)]
  let invS : Matrix (Fin 2) (Fin 2) ℚ := (4 * (a : ℚ) * b - 1)⁻¹ • B
  have hB : (!![(2 * a : ℤ), 1; 1, 2 * b].map (Int.castRingHom ℚ)) * B =
    (4 * (a : ℚ) * b - 1) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hmul : (!![(2 * a : ℤ), 1; 1, 2 * b].map (Int.castRingHom ℚ)) * invS = 1 := by
    rw [Matrix.mul_smul, hB, smul_smul, inv_mul_cancel₀ hdℚ, one_smul]
  have hinvS : invS = !![(2 * (b : ℚ)) / (4 * a * b - 1), -1 / (4 * a * b - 1);
      -1 / (4 * a * b - 1), (2 * (a : ℚ)) / (4 * a * b - 1)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [invS, B, div_eq_inv_mul]
  rw [← hinvS]; exact Matrix.inv_eq_right_inv hmul

private theorem seifertLinkingForm_upperOne_e0 (a b : ℤ)
    (hdet : ((!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ) +
      (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).det ≠ 0) :
    seifertLinkingForm (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ) hdet
        (DoubleCoverHomology.mk ![1, 0]) (DoubleCoverHomology.mk ![1, 0]) =
      (((2 * (b : ℚ)) / (4 * a * b - 1) : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  have hd : 4 * a * b - 1 ≠ 0 := by rwa [det_add_transpose_upperOne] at hdet
  rw [seifertLinkingForm_mk, inv_symm_upperOne a b hd]; congr 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem zmultiples_e0_upperOne (a b : ℤ) :
    AddSubgroup.zmultiples (DoubleCoverHomology.mk ![1, 0] :
      DoubleCoverHomology (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ)) = ⊤ := by
  let e := doubleCoverHomology_upperOne_equiv a b
  have he0 := doubleCoverHomology_upperOne_equiv_e0 a b
  rw [eq_top_iff]; intro x _; obtain ⟨m, hm⟩ := ZMod.intCast_surjective (e x)
  exact ⟨m, by apply e.injective; rw [map_zsmul, he0, zsmul_eq_mul, mul_one, hm]⟩

private theorem upperOne_not_hasLickorishUnknottingOneForm (a b c : ℤ) (p : ℕ)
    (hp : (4 * a * b - 1).natAbs = p) (hd_ne : 4 * a * b - 1 ≠ 0)
    (hc : ((c : ℚ) / (p : ℚ)) = (2 * (b : ℚ)) / (4 * a * b - 1))
    (hno : ∀ k : ZMod p, (c : ZMod p) * k ^ 2 ≠ 2 ∧ (c : ZMod p) * k ^ 2 ≠ -2) :
    ∃ hdet : ((!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ) +
        (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).det ≠ 0,
      ¬ HasLickorishUnknottingOneForm (!![a, (1 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ) hdet := by
  let V : Matrix (Fin 2) (Fin 2) ℤ := !![a, 1; 0, b]
  have hdet : (V + Vᵀ).det ≠ 0 := by rwa [det_add_transpose_upperOne]
  refine ⟨hdet, fun hL => ?_⟩
  have hdetAbs : (V + Vᵀ).det.natAbs = p := by rwa [det_add_transpose_upperOne]
  have hlk := seifertLinkingForm_upperOne_e0 a b hdet
  rw [← hc, ← hdetAbs] at hlk
  have hobs := exists_zmod_sq_eq_two_or_neg_two_of_hasLickorishUnknottingOneForm
    V hdet (DoubleCoverHomology.mk ![1, 0]) (zmultiples_e0_upperOne a b) c hlk hL
  rw [hdetAbs] at hobs
  rcases hobs with ⟨k, h2 | hneg2⟩
  · exact (hno k).1 h2
  · exact (hno k).2 hneg2

/-- Seifert matrix `!![2, 1; 0, 2]` for the two-bridge knot `7₄` (`det = 15`, `σ = -2`). -/
def knotSevenFourSeifertMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 2]

@[simp]
theorem knotSevenFourSeifertMatrix_apply (i j : Fin 2) :
    knotSevenFourSeifertMatrix i j = !![2, 1; 0, 2] i j := by rw [knotSevenFourSeifertMatrix]

private theorem knotSevenFour_eq : knotSevenFourSeifertMatrix = !![(2 : ℤ), 1; 0, 2] := by
  ext i j; rw [knotSevenFourSeifertMatrix_apply]

/-- Lickorish's 1985 obstruction for `7₄`: satisfies `(V - Vᵀ).det = 1`, `det(V + Vᵀ) = 15`,
cyclic `DoubleCoverHomology ≃+ ZMod 15`, yet fails `HasLickorishUnknottingOneForm`. -/
theorem knotSevenFourSeifertMatrix_not_hasLickorishUnknottingOneForm :
    (knotSevenFourSeifertMatrix - knotSevenFourSeifertMatrixᵀ).det = 1 ∧
      (knotSevenFourSeifertMatrix + knotSevenFourSeifertMatrixᵀ).det = 15 ∧
      Nonempty (DoubleCoverHomology knotSevenFourSeifertMatrix ≃+ ZMod 15) ∧
      ∃ hdet : (knotSevenFourSeifertMatrix + knotSevenFourSeifertMatrixᵀ).det ≠ 0,
        ¬ HasLickorishUnknottingOneForm knotSevenFourSeifertMatrix hdet := by
  rw [knotSevenFour_eq]
  have hno : ∀ k : ZMod 15, (4 : ZMod 15) * k ^ 2 ≠ 2 ∧ (4 : ZMod 15) * k ^ 2 ≠ -2 := by decide
  refine ⟨upperOne_knot_det 2 2, by simpa using det_add_transpose_upperOne 2 2,
    ⟨doubleCoverHomology_upperOne_equiv 2 2⟩,
    upperOne_not_hasLickorishUnknottingOneForm 2 2 4 15 rfl (by omega) (by norm_num) hno⟩

/-- Signature-zero Seifert matrix `!![2, 1; 0, -3]` (`det = -25`, `σ = 0`). -/
def sigZeroDet25SeifertMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, -3]

@[simp]
theorem sigZeroDet25SeifertMatrix_apply (i j : Fin 2) :
    sigZeroDet25SeifertMatrix i j = !![2, 1; 0, -3] i j := by rw [sigZeroDet25SeifertMatrix]

private theorem sigZeroDet25_eq : sigZeroDet25SeifertMatrix = !![(2 : ℤ), 1; 0, -3] := by
  ext i j; rw [sigZeroDet25SeifertMatrix_apply]

/-- The Seifert matrix `sigZeroDet25SeifertMatrix` has signature zero. -/
theorem sigZeroDet25SeifertMatrix_signature_eq_zero :
    Matrix.signature (sigZeroDet25SeifertMatrix.map ((↑) : ℤ → ℝ)) = 0 := by
  let Vℝ : Matrix (Fin 2) (Fin 2) ℝ := sigZeroDet25SeifertMatrix.map ((↑) : ℤ → ℝ)
  have hV : Vℝ = !![(2 : ℝ), 1; 0, -3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Vℝ, sigZeroDet25SeifertMatrix_apply]
  have hS : Vℝ + Vℝᵀ = !![(4 : ℝ), 1; 1, -6] := by
    rw [hV]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1 / 4, 1]
  have hP : IsUnit P.det := by rw [Matrix.det_fin_two]; norm_num [P]
  have hdiag : P * (Vℝ + Vℝᵀ) * Pᵀ = Matrix.diagonal ![4, -25 / 4] := by
    rw [hS]; ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [← Matrix.signature_add_transpose,
    Matrix.signature_eq_of_congr_diagonal hP hdiag, Fin.sum_univ_two]; norm_num

/-- Signature-zero obstruction witness: `sigZeroDet25SeifertMatrix` satisfies `(V - Vᵀ).det = 1`,
`det(V + Vᵀ) = -25`, `Matrix.signature = 0`, `DoubleCoverHomology ≃+ ZMod 25`, and fails
`HasLickorishUnknottingOneForm`. -/
theorem sigZeroDet25SeifertMatrix_not_hasLickorishUnknottingOneForm :
    (sigZeroDet25SeifertMatrix - sigZeroDet25SeifertMatrixᵀ).det = 1 ∧
      (sigZeroDet25SeifertMatrix + sigZeroDet25SeifertMatrixᵀ).det = -25 ∧
      Matrix.signature (sigZeroDet25SeifertMatrix.map ((↑) : ℤ → ℝ)) = 0 ∧
      Nonempty (DoubleCoverHomology sigZeroDet25SeifertMatrix ≃+ ZMod 25) ∧
      ∃ hdet : (sigZeroDet25SeifertMatrix + sigZeroDet25SeifertMatrixᵀ).det ≠ 0,
        ¬ HasLickorishUnknottingOneForm sigZeroDet25SeifertMatrix hdet := by
  have hsig := sigZeroDet25SeifertMatrix_signature_eq_zero
  rw [sigZeroDet25_eq] at hsig ⊢
  have hno : ∀ k : ZMod 25, (6 : ZMod 25) * k ^ 2 ≠ 2 ∧ (6 : ZMod 25) * k ^ 2 ≠ -2 := by decide
  refine ⟨upperOne_knot_det 2 (-3), by simpa using det_add_transpose_upperOne 2 (-3), hsig,
    ⟨doubleCoverHomology_upperOne_equiv 2 (-3)⟩,
    upperOne_not_hasLickorishUnknottingOneForm 2 (-3) 6 25 rfl (by omega) (by norm_num) hno⟩

private theorem trefoil_eq_upperOne :
    TauCeti.KnotTheory.trefoilSeifertMatrix = !![(-1 : ℤ), 1; 0, -1] := by
  ext i j; rw [TauCeti.KnotTheory.trefoilSeifertMatrix_apply]

private theorem figureEight_eq_upperOne :
    TauCeti.KnotTheory.figureEightSeifertMatrix = !![(1 : ℤ), 1; 0, -1] := by
  ext i j; rw [TauCeti.KnotTheory.figureEightSeifertMatrix_apply]

/-- Positive witness: `trefoilSeifertMatrix` (`det = 3`, `u = 1`) satisfies
`HasLickorishUnknottingOneForm`. -/
theorem trefoilSeifertMatrix_linkingForm_witness :
    (TauCeti.KnotTheory.trefoilSeifertMatrix - TauCeti.KnotTheory.trefoilSeifertMatrixᵀ).det = 1 ∧
      (TauCeti.KnotTheory.trefoilSeifertMatrix + TauCeti.KnotTheory.trefoilSeifertMatrixᵀ).det = 3 ∧
      Nonempty (DoubleCoverHomology TauCeti.KnotTheory.trefoilSeifertMatrix ≃+ ZMod 3) ∧
      ∃ hdet : (TauCeti.KnotTheory.trefoilSeifertMatrix +
          TauCeti.KnotTheory.trefoilSeifertMatrixᵀ).det ≠ 0,
        HasLickorishUnknottingOneForm TauCeti.KnotTheory.trefoilSeifertMatrix hdet := by
  rw [trefoil_eq_upperOne]
  have hdet3 := det_add_transpose_upperOne (-1) (-1)
  have hdet : ((!![(-1 : ℤ), 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) +
      (!![(-1 : ℤ), 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).det ≠ 0 := by omega
  refine ⟨upperOne_knot_det (-1) (-1), by simpa using hdet3,
    ⟨doubleCoverHomology_upperOne_equiv (-1) (-1)⟩, hdet,
    ⟨DoubleCoverHomology.mk ![1, 0], zmultiples_e0_upperOne (-1) (-1), Or.inr ?_⟩⟩
  have hdetAbs : ((!![(-1 : ℤ), 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) +
      (!![(-1 : ℤ), 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).det.natAbs = 3 := by
    rw [hdet3]; decide
  rw [hdetAbs]
  simpa [show (-2 : ℚ) / 3 = (2 * ((-1 : ℤ) : ℚ)) / (4 * (-1) * (-1) - 1) by norm_num] using
    seifertLinkingForm_upperOne_e0 (-1) (-1) hdet

/-- Positive witness: `figureEightSeifertMatrix` (`det = -5`, `σ = 0`, `u = 1`) satisfies
`HasLickorishUnknottingOneForm`. -/
theorem figureEightSeifertMatrix_linkingForm_witness :
    (TauCeti.KnotTheory.figureEightSeifertMatrix -
        TauCeti.KnotTheory.figureEightSeifertMatrixᵀ).det = 1 ∧
      (TauCeti.KnotTheory.figureEightSeifertMatrix +
        TauCeti.KnotTheory.figureEightSeifertMatrixᵀ).det = -5 ∧
      Matrix.signature (TauCeti.KnotTheory.figureEightSeifertMatrix.map ((↑) : ℤ → ℝ)) = 0 ∧
      Nonempty (DoubleCoverHomology TauCeti.KnotTheory.figureEightSeifertMatrix ≃+ ZMod 5) ∧
      ∃ hdet : (TauCeti.KnotTheory.figureEightSeifertMatrix +
          TauCeti.KnotTheory.figureEightSeifertMatrixᵀ).det ≠ 0,
        HasLickorishUnknottingOneForm TauCeti.KnotTheory.figureEightSeifertMatrix hdet := by
  have hsig : Matrix.signature (TauCeti.KnotTheory.figureEightSeifertMatrix.map ((↑) : ℤ →
    ℝ)) = 0 :=
    TauCeti.KnotTheory.signature_figureEightSeifertMatrix
  rw [figureEight_eq_upperOne] at hsig ⊢
  have hdet5 := det_add_transpose_upperOne 1 (-1)
  have hdet : ((!![(1 : ℤ), 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) +
      (!![(1 : ℤ), 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).det ≠ 0 := by omega
  refine ⟨upperOne_knot_det 1 (-1), by simpa using hdet5, hsig,
    ⟨doubleCoverHomology_upperOne_equiv 1 (-1)⟩, hdet,
    ⟨DoubleCoverHomology.mk ![1, 0], zmultiples_e0_upperOne 1 (-1), Or.inl ?_⟩⟩
  have hdetAbs : ((!![(1 : ℤ), 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) +
      (!![(1 : ℤ), 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).det.natAbs = 5 := by
    rw [hdet5]; decide
  rw [hdetAbs]
  simpa [show (2 : ℚ) / 5 = (2 * ((-1 : ℤ) : ℚ)) / (4 * 1 * (-1) - 1) by norm_num] using
    seifertLinkingForm_upperOne_e0 1 (-1) hdet

private noncomputable def doubleCoverHomologyFromBlocksEquiv
    {ι κ : Type*} [Fintype ι] [Fintype κ] (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) :
    DoubleCoverHomology (Matrix.fromBlocks V 0 0 W) ≃+
      DoubleCoverHomology V × DoubleCoverHomology W := by
  have hsum : Matrix.fromBlocks V 0 0 W + (Matrix.fromBlocks V 0 0 W)ᵀ =
      Matrix.fromBlocks (V + Vᵀ) 0 0 (W + Wᵀ) := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_add]; simp
  let q : (ι ⊕ κ → ℤ) →+ DoubleCoverHomology V × DoubleCoverHomology W :=
    { toFun := fun x => (DoubleCoverHomology.mk (x ∘ Sum.inl), DoubleCoverHomology.mk (x ∘ Sum.inr))
      map_zero' := rfl, map_add' := fun x y => by ext <;> rfl }
  have hker_fwd : ∀ z ∈ (LinearMap.range (Matrix.fromBlocks V 0 0 W +
      (Matrix.fromBlocks V 0 0 W)ᵀ).mulVecLin).toAddSubgroup, q z = 0 := by
    rintro z ⟨w, rfl⟩; rw [hsum]
    change (DoubleCoverHomology.mk _, DoubleCoverHomology.mk _) = (0, 0)
    refine Prod.ext ?_ ?_
    · dsimp only; rw [DoubleCoverHomology.mk_def, Submodule.Quotient.mk_eq_zero]
      refine ⟨w ∘ Sum.inl, ?_⟩; ext i
      change ((V + Vᵀ) *ᵥ (w ∘ Sum.inl)) i =
        (Matrix.fromBlocks (V + Vᵀ) 0 0 (W + Wᵀ) *ᵥ w) (Sum.inl i)
      rw [Matrix.fromBlocks_mulVec]; simp
    · dsimp only; rw [DoubleCoverHomology.mk_def, Submodule.Quotient.mk_eq_zero]
      refine ⟨w ∘ Sum.inr, ?_⟩; ext j
      change ((W + Wᵀ) *ᵥ (w ∘ Sum.inr)) j =
        (Matrix.fromBlocks (V + Vᵀ) 0 0 (W + Wᵀ) *ᵥ w) (Sum.inr j)
      rw [Matrix.fromBlocks_mulVec]; simp
  let toFun : DoubleCoverHomology (Matrix.fromBlocks V 0 0 W) →+
      DoubleCoverHomology V × DoubleCoverHomology W :=
    QuotientAddGroup.lift (LinearMap.range (Matrix.fromBlocks V 0 0 W +
      (Matrix.fromBlocks V 0 0 W)ᵀ).mulVecLin).toAddSubgroup q hker_fwd
  refine AddEquiv.ofBijective toFun ⟨(injective_iff_map_eq_zero toFun).mpr fun z hz => ?_, fun ⟨a,
    b⟩ => ?_⟩
  · induction z using Quotient.inductionOn with | _ x =>
    change (DoubleCoverHomology.mk (x ∘ Sum.inl), DoubleCoverHomology.mk (x ∘ Sum.inr)) =
      (0, 0) at hz
    have hx' := Prod.ext_iff.mp hz
    have hu' : x ∘ Sum.inl ∈ LinearMap.range (V + Vᵀ).mulVecLin :=
      (Submodule.Quotient.mk_eq_zero _).mp (by simpa [DoubleCoverHomology.mk_def] using hx'.1)
    have hv' : x ∘ Sum.inr ∈ LinearMap.range (W + Wᵀ).mulVecLin :=
      (Submodule.Quotient.mk_eq_zero _).mp (by simpa [DoubleCoverHomology.mk_def] using hx'.2)
    rcases hu' with ⟨u, hu⟩; rcases hv' with ⟨v, hv⟩
    change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero, hsum]
    refine ⟨Sum.elim u v, ?_⟩; ext s
    change (Matrix.fromBlocks (V + Vᵀ) 0 0 (W + Wᵀ) *ᵥ Sum.elim u v) s = x s
    rw [Matrix.fromBlocks_mulVec]
    cases s with
    | inl i => simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero]; exact congrFun hu i
    | inr j => simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add]; exact congrFun hv j
  · induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    refine ⟨Submodule.Quotient.mk (Sum.elim x y), ?_⟩
    change (DoubleCoverHomology.mk ((Sum.elim x y) ∘ Sum.inl),
      DoubleCoverHomology.mk ((Sum.elim x y) ∘ Sum.inr)) =
        (Submodule.Quotient.mk x, Submodule.Quotient.mk y)
    ext <;> rfl

/-- Wendt--Nakanishi witness: `3₁ # 3₁` has double cover homology `ZMod 3 × ZMod 3`, whose
minimum generator count is `2` (obstructing any `1 × 1` surgery presentation and certifying
`u(3₁ # 3₁) ≥ 2`). -/
theorem trefoilConnectedSum_minGenCount_eq_two :
    Nonempty (DoubleCoverHomology
        (Matrix.fromBlocks TauCeti.KnotTheory.trefoilSeifertMatrix 0 0
          TauCeti.KnotTheory.trefoilSeifertMatrix) ≃+ ZMod 3 × ZMod 3) ∧
      minGenCount (DoubleCoverHomology
        (Matrix.fromBlocks TauCeti.KnotTheory.trefoilSeifertMatrix 0 0
          TauCeti.KnotTheory.trefoilSeifertMatrix)) = 2 := by
  have heT : Nonempty (DoubleCoverHomology TauCeti.KnotTheory.trefoilSeifertMatrix ≃+ ZMod 3) := by
    rw [trefoil_eq_upperOne]; exact ⟨doubleCoverHomology_upperOne_equiv (-1) (-1)⟩
  rcases heT with ⟨eT⟩
  let e : DoubleCoverHomology (Matrix.fromBlocks TauCeti.KnotTheory.trefoilSeifertMatrix 0 0
      TauCeti.KnotTheory.trefoilSeifertMatrix) ≃+ ZMod 3 × ZMod 3 :=
    (doubleCoverHomologyFromBlocksEquiv _ _).trans (eT.prodCongr eT)
  refine ⟨⟨e⟩, ?_⟩
  rw [minGenCount_eq_of_addEquiv e]
  have h2 : HasGenBound (ZMod 3 × ZMod 3) 2 := by
    let gen2 : (Fin 2 → ℤ) →+ ZMod 3 × ZMod 3 :=
      { toFun := fun x => ((x 0 : ZMod 3), (x 1 : ZMod 3))
        map_zero' := by ext <;> simp, map_add' := fun x y => by ext <;> simp }
    refine ⟨gen2, fun ⟨a, b⟩ => ?_⟩
    obtain ⟨ja, rfl⟩ := ZMod.intCast_surjective a; obtain ⟨jb, rfl⟩ := ZMod.intCast_surjective b
    exact ⟨![ja, jb], rfl⟩
  have hnot0 : ¬ HasGenBound (ZMod 3 × ZMod 3) 0 := by
    rintro ⟨f, hf⟩; obtain ⟨x, hx⟩ := hf (1, 0)
    rw [Subsingleton.elim x 0, map_zero] at hx; exact absurd (congrArg Prod.fst hx) (by decide)
  have hnot1 : ¬ HasGenBound (ZMod 3 × ZMod 3) 1 := by
    rintro ⟨f, hf⟩
    let g : ZMod 3 × ZMod 3 := f (fun _ => 1)
    have h3z : (3 : ZMod 3) = 0 := by decide
    have h3g : (3 : ℤ) • g = 0 := by ext <;> simp [zsmul_eq_mul, h3z]
    have hcard : ∀ y : ZMod 3 × ZMod 3, y ∈ ({0, g, 2 • g} : Finset (ZMod 3 × ZMod 3)) := by
      intro y; obtain ⟨x, rfl⟩ := hf y
      have hx : x = (x 0) • (fun _ : Fin 1 => (1 : ℤ)) := by ext i; fin_cases i; simp
      have hfx : f x = (x 0) • g := by conv_lhs => rw [hx, map_zsmul]
      rw [hfx]
      have hmod : x 0 = 3 * (x 0 / 3) + x 0 % 3 := (Int.mul_ediv_add_emod (x 0) 3).symm
      have hrem : x 0 % 3 = 0 ∨ x 0 % 3 = 1 ∨ x 0 % 3 = 2 := by omega
      have hstep : (x 0) • g = (x 0 % 3) • g := by
        calc (x 0) • g = (3 * (x 0 / 3) + x 0 % 3) • g := by rw [← hmod]
          _ = (x 0 / 3) • ((3 : ℤ) • g) + (x 0 % 3) • g := by
              rw [add_zsmul, mul_comm (3 : ℤ), mul_zsmul]
          _ = (x 0 % 3) • g := by rw [h3g, smul_zero, zero_add]
      rw [hstep]
      rcases hrem with h0 | h1 | h2'
      · simp [h0]
      · simp [h1]
      · simp [h2', show (2 : ℤ) • g = 2 • g by rfl]
    have hle := Finset.card_le_card (fun y (_ : y ∈ Finset.univ) => hcard y)
    have hle2 : ({g, 2 • g} : Finset (ZMod 3 × ZMod 3)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have hle3 : ({0, g, 2 • g} : Finset (ZMod 3 × ZMod 3)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hle2)
    have h9 : (Finset.univ : Finset (ZMod 3 × ZMod 3)).card = 9 := by decide
    omega
  apply le_antisymm (minGenCount_le_of_hasGenBound h2)
  by_contra hlt
  have hmem := hasGenBound_minGenCount h2
  have hlt2 : minGenCount (ZMod 3 × ZMod 3) < 2 := Nat.lt_of_not_ge hlt
  interval_cases hmc : minGenCount (ZMod 3 × ZMod 3)
  · exact hnot0 (hmc ▸ hmem)
  · exact hnot1 (hmc ▸ hmem)

/-- Sharpness witness for the `+2` rank-1 crossing-jump bound: adding the positive rank-1 band
twist `vecMulVec ![1, 0] ![1, 0]` to `trefoilSeifertMatrix` (`σ = -2`) produces a Seifert matrix
with signature `0`, realizing the exact maximum jump `+2`. -/
theorem trefoil_signedBandTwist_sharpWitness :
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.KnotTheory.trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)
    let u : Fin 2 → ℝ := ![1, 0]
    let V₁ : Matrix (Fin 2) (Fin 2) ℝ := V₀ + Matrix.vecMulVec u u
    SignedCrossingChain ⟨2, V₀⟩ ⟨2, V₁⟩ 1 0 ∧
      TauCeti.KnotTheory.tristramLevineSignature V₀ (-1) = -2 ∧
      TauCeti.KnotTheory.tristramLevineSignature V₁ (-1) = 0 ∧
      TauCeti.KnotTheory.tristramLevineSignature V₁ (-1) -
        TauCeti.KnotTheory.tristramLevineSignature V₀ (-1) = 2 := by
  dsimp only
  let V₀ : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.KnotTheory.trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)
  let u : Fin 2 → ℝ := ![1, 0]
  let V₁ : Matrix (Fin 2) (Fin 2) ℝ := V₀ + Matrix.vecMulVec u u
  have hchain : SignedCrossingChain ⟨2, V₀⟩ ⟨2, V₁⟩ 1 0 :=
    (SignedCrossingStep.posTwist V₀ u).toChain
  have hsig0 : TauCeti.KnotTheory.tristramLevineSignature V₀ (-1) = -2 := by
    rw [TauCeti.KnotTheory.tristramLevineSignature_neg_one]
    exact TauCeti.KnotTheory.signature_trefoilSeifertMatrix
  have hsig1 : TauCeti.KnotTheory.tristramLevineSignature V₁ (-1) = 0 := by
    rw [TauCeti.KnotTheory.tristramLevineSignature_neg_one, ← Matrix.signature_add_transpose]
    have hV₀ : V₀ = !![(-1 : ℝ), 1; 0, -1] := by
      dsimp [V₀]; rw [trefoil_eq_upperOne]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hV₁ : V₁ = !![(0 : ℝ), 1; 0, -1] := by
      dsimp [V₁]; rw [hV₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [u]
    have hS : V₁ + V₁ᵀ = !![(0 : ℝ), 1; 1, -2] := by
      rw [hV₁]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 0, 1]
    have hP : IsUnit P.det := by rw [Matrix.det_fin_two]; norm_num [P]
    have hdiag : P * (V₁ + V₁ᵀ) * Pᵀ = Matrix.diagonal ![1 / 2, -2] := by
      rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.signature_eq_of_congr_diagonal hP hdiag, Fin.sum_univ_two]; norm_num
  refine ⟨hchain, hsig0, hsig1, ?_⟩
  rw [hsig0, hsig1]; norm_num

end KnotTheory.LatinGordianLieWeight
