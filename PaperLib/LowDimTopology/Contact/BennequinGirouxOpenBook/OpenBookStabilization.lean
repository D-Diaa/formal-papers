/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm
public import PaperLib.KnotTheory.SeifertMatrix.Nonsingular
public import PaperLib.KnotTheory.TristramLevine.Basic
public import PaperLib.LowDimTopology.Contact.BennequinGirouxOpenBook.MurasugiSum
public import PaperLib.LowDimTopology.Contact.BennequinGirouxOpenBook.SymplecticRadicalForm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.KnotTheory.TristramLevine.Jump
import PaperLib.KnotTheory.TristramLevine.Nullity
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.KnotTheory.TristramLevine.Enlargement

/-!
# Abstract Open Books and Positive/Negative Hopf-Band Stabilization

This module formalizes algebraic abstract open books `(Σ, φ)` and positive/negative Hopf-band
stabilization under standard Lean axioms, coupling the page topology `(g, b)`, the free page
fundamental group `π₁(Σ) = FreeGroup (Fin (2g + b - 1))`, the algebraic monodromy automorphism
`φ_*`, the boundary-component loops and arc-twist relators, and the integral Seifert linking
matrix `V` on `H₁(Σ; ℤ) ≅ ℤ^{2g + b - 1}`.

In particular:
- `V - Vᵀ` (`TauCeti.KnotTheory.seifertIntersection V`) is unimodularly congruent over `ℤ` to
  `sympRadIntersection g k = Matrix.symplecticBlockDiag g ℤ ⊕ 0_k`, forcing `V = Vᵀ` on genus-`0`
  pages and `TauCeti.KnotTheory.IsKnotSeifertMatrix V` on connected-binding (`b = 1`) pages.
- Whenever `V` is unimodular, `freeGroupAbMatrix OB.monodromy.toMonoidHom = Vᵀ⁻¹ * V`.
- Both Hopf-band plumbing topologies are formalized: `hopfStabilizationSameBoundary`
  (`(g, b) ↦ (g, b + 1)`, `a = (V - Vᵀ) *ᵥ [w₀]`, new cocore twist `t ^ ε`) and
  `hopfStabilizationDistinctBoundary` (`(g, b) ↦ (g + 1, b - 1)`, `[c_{j₀}] ⬝ᵥ a = 1`, recovering
  `t = 1` in `π₁(M)` from the stabilized monodromy on an invariant transverse word `w₀`).

## Main definitions

- `AbstractOpenBook`, `abstractOpenBookPi1`, `abstractOpenBookSeifertDet`,
  `abstractOpenBookKnotDet`, `abstractOpenBookAlexander`, `abstractOpenBookTristramLevine`.
- `hopfStabilizationSameBoundary`, `hopfStabilizationSameBoundaryZero`,
  `hopfStabilizationDistinctBoundary`.
- `abstractOpenBookDisk`, `abstractOpenBookPosHopfAnnulus`, `abstractOpenBookNegHopfAnnulus`,
  `abstractOpenBookTrefoil`, `abstractOpenBookFigureEight`.

## Main results

- `AbstractOpenBook.seifertIntersection_rank_eq`,
  `AbstractOpenBook.isKnotSeifertMatrix_of_boundaryCount_one`,
  `AbstractOpenBook.seifertIntersection_eq_zero_of_genus_zero`.
- `hopfStabilizationSameBoundaryPi1Equiv`, `hopfStabilizationDistinctBoundaryPi1Equiv`,
  `hopfStabilizationDistinctBoundary_monodromy_pos_ne_neg`,
  `abstractOpenBookTrefoil_monodromy_last_ne`, `abstractOpenBook_hopfStabilization`.

## References

- E. Giroux, *Géométrie de contact: de la dimension trois vers les dimensions supérieures*, in
  *Proceedings of the International Congress of Mathematicians, Vol. II (Beijing, 2002)*, Higher
  Education Press, 2002, pp. 405–414, `arXiv:math/0305129`, `doi:10.48550/arxiv.math/0305129`.
- J. B. Etnyre, *Lectures on open book decompositions and contact structures*, in *Floer Homology,
  Gauge Theory, and Low-Dimensional Topology*, Clay Math. Proc., vol. 5, Amer. Math. Soc., 2006,
  pp. 103–141, `arXiv:math/0409402`, `doi:10.48550/arxiv.math/0409402`.
- B. Ozbagci and A. I. Stipsicz, *Surgery on Contact 3-Manifolds and Stein Surfaces*, Bolyai Soc.
  Math. Stud., vol. 13, Springer-Verlag, Berlin, 2004, `doi:10.1007/978-3-662-10167-4`.
- J. R. Stallings, *Constructions of fibred knots and links*, in *Algebraic and Geometric Topology
  (Stanford, 1976), Part 2*, Proc. Sympos. Pure Math., vol. 32, Amer. Math. Soc., Providence, RI,
  1978, pp. 55–60, `doi:10.1090/pspum/032.2/520522`.
- L. Rudolph, *Quasipositive plumbing (constructions of quasipositive knots and links, V)*, Proc.
  Amer. Math. Soc. **126** (1998), no. 1, 257–267, `doi:10.1090/s0002-9939-98-04407-4`.
-/

namespace PaperLib.LowDimTopology.Contact

open scoped Matrix
open Matrix

public section

/-- An algebraic abstract open book `(Σ, φ)` on a compact orientable page of genus `g` and
`b = k + 1 ≥ 1` binding components, with coupled free page fundamental group
`FreeGroup (Fin (2 * g + k))`, algebraic monodromy automorphism `monodromy`, boundary-arc twist
relators `boundaryTwists`, boundary-component loops `boundaryLoops`, and integral Seifert linking
matrix `seifertMatrix` whose skew-symmetrization realizes the rank-`2g` surface intersection form
and whose unimodular monodromy `Vᵀ⁻¹ * V` matches `monodromy` on `H₁(Σ; ℤ)`. -/
structure AbstractOpenBook (g k : ℕ) : Type where
  /-- Algebraic monodromy automorphism `φ_* : π₁(Σ) ≃* π₁(Σ)`. -/
  monodromy : FreeGroup (Fin (2 * g + k)) ≃* FreeGroup (Fin (2 * g + k))
  /-- Boundary-arc twist relators `τ_j = φ(δ_j) δ_j⁻¹` for `0 ≤ j < k`. -/
  boundaryTwists : Fin k → FreeGroup (Fin (2 * g + k))
  /-- Loops `c_j` around the `k` non-basepoint boundary components `∂_{j+1} Σ`. -/
  boundaryLoops : Fin k → FreeGroup (Fin (2 * g + k))
  /-- Integral Seifert linking matrix `V` on `H₁(Σ; ℤ) ≅ ℤ^{2g + k}`. -/
  seifertMatrix : Matrix (Fin (2 * g + k)) (Fin (2 * g + k)) ℤ
  /-- The skew-symmetric form `V - Vᵀ` realizes the rank-`2g` intersection form of `Σ_{g, k+1}`
  up to unimodular integral congruence. -/
  intersection_congr :
    ∃ P : Matrix (Fin (2 * g + k)) (Fin (2 * g + k)) ℤ,
      IsUnit P.det ∧
        P * TauCeti.KnotTheory.seifertIntersection seifertMatrix * Pᵀ = sympRadIntersection g k
  /-- Whenever `V` is unimodular, the homology action of `monodromy` equals `Vᵀ⁻¹ * V`. -/
  monodromy_seifert_compat :
    TauCeti.KnotTheory.IsUnimodularSeifertMatrix seifertMatrix →
      freeGroupAbMatrix monodromy.toMonoidHom = seifertMatrixᵀ⁻¹ * seifertMatrix
  /-- Boundary loops lie in the radical of the intersection form `V - Vᵀ`. -/
  boundaryLoop_rad :
    ∀ j : Fin k,
      TauCeti.KnotTheory.seifertIntersection seifertMatrix *ᵥ
        Multiplicative.toAdd (freeGroupAb (2 * g + k) (boundaryLoops j)) = 0
  /-- Monodromy conjugation relation `φ(c_j) = τ_j c_j τ_j⁻¹` on each boundary loop. -/
  boundaryLoop_monodromy :
    ∀ j : Fin k,
      monodromy (boundaryLoops j) =
        boundaryTwists j * boundaryLoops j * (boundaryTwists j)⁻¹

/-- Number `b = k + 1 ≥ 1` of binding / boundary components of the page `Σ`. -/
def AbstractOpenBook.boundaryCount {g k : ℕ} (_ : AbstractOpenBook g k) : ℕ :=
  k + 1

/-- Definitional formula for `AbstractOpenBook.boundaryCount`. -/
theorem AbstractOpenBook.boundaryCount_def {g k : ℕ} (OB : AbstractOpenBook g k) :
    OB.boundaryCount = k + 1 := by rfl

/-- Every abstract open book has nonempty binding (`1 ≤ OB.boundaryCount`). -/
theorem AbstractOpenBook.boundaryCount_pos {g k : ℕ} (OB : AbstractOpenBook g k) :
    1 ≤ OB.boundaryCount :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Euler characteristic `χ(Σ) = 2 - 2g - (k + 1) = 1 - (2g + k)` of the page of an open book. -/
def AbstractOpenBook.eulerChar {g k : ℕ} (_ : AbstractOpenBook g k) : ℤ :=
  2 - 2 * (g : ℤ) - ((k + 1 : ℕ) : ℤ)

/-- Definitional formula for `AbstractOpenBook.eulerChar`. -/
theorem AbstractOpenBook.eulerChar_def {g k : ℕ} (OB : AbstractOpenBook g k) :
    OB.eulerChar = 2 - 2 * (g : ℤ) - ((k + 1 : ℕ) : ℤ) := by rfl

/-- Relation `χ(Σ) = 1 - b₁(Σ)` between page Euler characteristic and page first Betti number. -/
theorem AbstractOpenBook.eulerChar_eq_one_sub_rank {g k : ℕ} (OB : AbstractOpenBook g k) :
    OB.eulerChar = 1 - ((2 * g + k : ℕ) : ℤ) := by
  simp only [eulerChar_def]
  push_cast
  ring

/-- The rational rank of the skew-symmetric intersection matrix `V - Vᵀ` equals `2 * g`. -/
theorem AbstractOpenBook.seifertIntersection_rank_eq {g k : ℕ} (OB : AbstractOpenBook g k) :
    ((TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix).map
      (Int.castRingHom ℚ)).rank = 2 * g := by
  obtain ⟨P, hP, hcongr⟩ := OB.intersection_congr
  let f := Int.castRingHom ℚ
  have hmap : P.map f * (TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix).map f *
      (P.map f)ᵀ = (sympRadIntersection g k).map f := by
    have htr : (P.map f)ᵀ = Pᵀ.map f := by ext i j; rfl
    rw [htr, ← hcongr, Matrix.map_mul, Matrix.map_mul]
  have hdetP : IsUnit (P.map f).det := by
    have hd : (P.map f).det = f P.det := by
      simpa using (RingHom.map_det f P).symm
    rw [hd]
    exact hP.map f
  have hdetPT : IsUnit (P.map f)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact hdetP
  have hr := rank_sympRadIntersection_rat g k
  rw [← hmap] at hr
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetPT,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetP] at hr
  exact hr

/-- When the binding is connected (`k = 0`, `b = 1`), `OB.seifertMatrix` is automatically a
knot Seifert matrix (`det(V - Vᵀ) = 1`). -/
theorem AbstractOpenBook.isKnotSeifertMatrix_of_boundaryCount_one {g : ℕ}
    (OB : AbstractOpenBook g 0) :
    TauCeti.KnotTheory.IsKnotSeifertMatrix OB.seifertMatrix := by
  obtain ⟨P, hP, hcongr⟩ := OB.intersection_congr
  have hdet := congrArg Matrix.det hcongr
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sympRadIntersection_zero_right] at hdet
  have hdet_symp : ((Matrix.symplecticBlockDiag g ℤ).submatrix
      (finCongr (Nat.add_zero (2 * g))) (finCongr (Nat.add_zero (2 * g)))).det = 1 := by
    rw [Matrix.det_submatrix_equiv_self]
    have hpf := (Matrix.isAlternating_symplecticBlockDiag g ℤ).pfaffian_sq_eq_det
    rw [Matrix.pfaffian_symplecticBlockDiag] at hpf
    simp [← hpf]
  rw [hdet_symp] at hdet
  rw [TauCeti.KnotTheory.isKnotSeifertMatrix_def]
  rcases Int.isUnit_iff.mp hP with h1 | hm1
  · rw [h1] at hdet; simpa using hdet
  · rw [hm1] at hdet; linarith

/-- On every genus-`0` planar page, the skew-symmetric intersection form `V - Vᵀ` vanishes
identically (so `V = Vᵀ`). -/
theorem AbstractOpenBook.seifertIntersection_eq_zero_of_genus_zero {k : ℕ}
    (OB : AbstractOpenBook 0 k) :
    TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix = 0 := by
  obtain ⟨P, hP, hcongr⟩ := OB.intersection_congr
  rw [sympRadIntersection_zero_left] at hcongr
  have hPT : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hP
  have h1 := congrArg (fun M ↦ P⁻¹ * M * Pᵀ⁻¹) hcongr
  simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPT, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul] at h1
  exact h1

/-- Normal subgroup of `π₁(Σ)` generated by monodromy relators `φ(x) x⁻¹` and boundary twists. -/
def abstractOpenBookRelSubgroup {g k : ℕ} (OB : AbstractOpenBook g k) :
    Subgroup (FreeGroup (Fin (2 * g + k))) :=
  Subgroup.normalClosure
    (Set.range (fun x ↦ OB.monodromy x * x⁻¹) ∪ Set.range OB.boundaryTwists)

/-- Unfolding equation for `abstractOpenBookRelSubgroup`. -/
theorem abstractOpenBookRelSubgroup_eq {g k : ℕ} (OB : AbstractOpenBook g k) :
    abstractOpenBookRelSubgroup OB =
      Subgroup.normalClosure
        (Set.range (fun x ↦ OB.monodromy x * x⁻¹) ∪ Set.range OB.boundaryTwists) := by rfl

/-- Universal property of `abstractOpenBookRelSubgroup OB` against any normal subgroup `N`. -/
theorem abstractOpenBookRelSubgroup_le_iff {g k : ℕ} (OB : AbstractOpenBook g k)
    {N : Subgroup (FreeGroup (Fin (2 * g + k)))} [N.Normal] :
    abstractOpenBookRelSubgroup OB ≤ N ↔
      (∀ x, OB.monodromy x * x⁻¹ ∈ N) ∧ (∀ j, OB.boundaryTwists j ∈ N) := by
  rw [abstractOpenBookRelSubgroup_eq]
  refine ⟨fun h ↦ ⟨fun x ↦ h (Subgroup.subset_normalClosure (Or.inl ⟨x, rfl⟩)),
      fun j ↦ h (Subgroup.subset_normalClosure (Or.inr ⟨j, rfl⟩))⟩, ?_⟩
  rintro ⟨hm, ht⟩
  refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
  rcases hy with ⟨x, rfl⟩ | ⟨j, rfl⟩
  · exact hm x
  · exact ht j

/-- Normality of `abstractOpenBookRelSubgroup OB` (keyed on project-owned head symbol). -/
instance abstractOpenBookRelSubgroup_normal {g k : ℕ} (OB : AbstractOpenBook g k) :
    (abstractOpenBookRelSubgroup OB).Normal := by
  unfold abstractOpenBookRelSubgroup
  infer_instance

/-- Fundamental group `π₁(M(Σ, φ))` of the closed 3-manifold supported by an abstract open book. -/
abbrev abstractOpenBookPi1 {g k : ℕ} (OB : AbstractOpenBook g k) : Type :=
  FreeGroup (Fin (2 * g + k)) ⧸ abstractOpenBookRelSubgroup OB

/-- Determinant `det(V)` of the Seifert linking matrix (invariant under unimodular congruence). -/
def abstractOpenBookSeifertDet {g k : ℕ} (OB : AbstractOpenBook g k) : ℤ :=
  OB.seifertMatrix.det

/-- Characterization of `abstractOpenBookSeifertDet`. -/
theorem abstractOpenBookSeifertDet_eq {g k : ℕ} (OB : AbstractOpenBook g k) :
    abstractOpenBookSeifertDet OB = OB.seifertMatrix.det := by rfl

/-- Knot determinant `|Δ_V(-1)| = |det(V + Vᵀ)|` of the Seifert linking matrix. -/
noncomputable def abstractOpenBookKnotDet {g k : ℕ} (OB : AbstractOpenBook g k) : ℕ :=
  TauCeti.KnotTheory.knotDeterminant OB.seifertMatrix

/-- Characterization of `abstractOpenBookKnotDet`. -/
theorem abstractOpenBookKnotDet_eq {g k : ℕ} (OB : AbstractOpenBook g k) :
    abstractOpenBookKnotDet OB = TauCeti.KnotTheory.knotDeterminant OB.seifertMatrix := by rfl

/-- Conway-normalized Alexander polynomial `Δ_V(T)` of the Seifert linking matrix. -/
noncomputable def abstractOpenBookAlexander {g k : ℕ} (OB : AbstractOpenBook g k) :
    LaurentPolynomial ℤ :=
  TauCeti.KnotTheory.alexander OB.seifertMatrix

/-- Characterization of `abstractOpenBookAlexander`. -/
theorem abstractOpenBookAlexander_eq {g k : ℕ} (OB : AbstractOpenBook g k) :
    abstractOpenBookAlexander OB = TauCeti.KnotTheory.alexander OB.seifertMatrix := by rfl

/-- Levine–Tristram signature `σ_ω(V)` at `ω : ℂ` of the Seifert linking matrix. -/
noncomputable def abstractOpenBookTristramLevine {g k : ℕ} (OB : AbstractOpenBook g k)
    (ω : ℂ) : ℤ :=
  TauCeti.KnotTheory.tristramLevineSignature (OB.seifertMatrix.map ((↑) : ℤ → ℝ)) ω

/-- Characterization of `abstractOpenBookTristramLevine`. -/
theorem abstractOpenBookTristramLevine_eq {g k : ℕ} (OB : AbstractOpenBook g k) (ω : ℂ) :
    abstractOpenBookTristramLevine OB ω =
      TauCeti.KnotTheory.tristramLevineSignature (OB.seifertMatrix.map ((↑) : ℤ → ℝ)) ω := by rfl

/-- Unimodular congruence invariance of `abstractOpenBookSeifertDet`. -/
theorem seifertDet_congr {r : ℕ} {P V : Matrix (Fin r) (Fin r) ℤ} (hP : IsUnit P.det) :
    (P * V * Pᵀ).det = V.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases Int.isUnit_iff.mp hP with h | h <;> simp [h]

/-! ### Same-Boundary and Distinct-Boundary Hopf-Band Stabilizations -/

/-- Same-boundary Hopf-band stabilization `(g, b) ↦ (g, b + 1)` along an anchored word `w₀`:
plumbs a Hopf band of sign `s` with arc vector `a = (V - Vᵀ) *ᵥ [w₀]`, adding a new boundary
component `ι(w₀)⁻¹ * t` with cocore twist relator `t ^ ε` (`ε = s.selfLinking`). -/
def hopfStabilizationSameBoundary {g k : ℕ} (OB : AbstractOpenBook g k)
    (s : HopfStabilizationSign) (w₀ : AnchoredWord (2 * g + k))
    (h_disj : ∀ j : Fin k,
      dehnTwistShear s
          (TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix *ᵥ
            Multiplicative.toAdd (freeGroupAb (2 * g + k) w₀.toWord))
          w₀ 0 (FreeGroup.map Fin.castSucc (OB.boundaryLoops j)) =
        FreeGroup.map Fin.castSucc (OB.boundaryLoops j)) :
    AbstractOpenBook g (k + 1) :=
  let r := 2 * g + k
  let Ω : Matrix (Fin r) (Fin r) ℤ := TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix
  let v₀ : Fin r → ℤ := Multiplicative.toAdd (freeGroupAb r w₀.toWord)
  let a : Fin r → ℤ := Ω *ᵥ v₀
  let w : FreeGroup (Fin r) := OB.monodromy w₀.toWord * w₀.toWord⁻¹
  let t : FreeGroup (Fin (r + 1)) := FreeGroup.of (Fin.last r)
  let ε := s.selfLinking
  let M := murasugiExtMonodromy OB.monodromy w
  let T := dehnTwistShear s a w₀ 0
  let φ' : FreeGroup (Fin (r + 1)) ≃* FreeGroup (Fin (r + 1)) :=
    (M.trans T).trans (MulAut.conj (t ^ ε))
  have hΩ_alt : Ω.IsAlternating := by
    change (OB.seifertMatrix - OB.seifertMatrixᵀ).IsAlternating
    rw [Matrix.isAlternating_iff]
    exact ⟨by ext i j; simp, fun i ↦ by simp⟩
  have ha_pair : a ⬝ᵥ v₀ = 0 := by
    have hskew : ∀ x y, Ω x y = -Ω y x :=
      fun x y ↦ congrFun (congrFun (Matrix.isAlternating_iff.mp hΩ_alt).1 y) x
    have hsum : (∑ x : Fin r, ∑ y : Fin r, v₀ x * Ω x y * v₀ y) = 0 := by
      have hneg : (∑ x : Fin r, ∑ y : Fin r, v₀ x * Ω x y * v₀ y) =
          -(∑ x : Fin r, ∑ y : Fin r, v₀ x * Ω x y * v₀ y) := by
        conv_lhs => rw [Finset.sum_comm]; arg 2; ext y; arg 2; ext x; rw [hskew x y]
        simp only [Finset.sum_neg_distrib, mul_neg, neg_mul]
        congr 1; refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
      omega
    have hdot : a ⬝ᵥ v₀ = -(∑ x : Fin r, ∑ y : Fin r, v₀ x * Ω x y * v₀ y) := by
      simp only [a, dotProduct, Matrix.mulVec, Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [hskew y x]; ring
    rw [hdot, hsum, neg_zero]
  { monodromy := φ'
    boundaryTwists := Fin.lastCases (t ^ ε) fun j ↦
      t ^ ε * T (FreeGroup.map Fin.castSucc (OB.boundaryTwists j))
    boundaryLoops := Fin.lastCases ((FreeGroup.map Fin.castSucc w₀.toWord)⁻¹ * t) fun j ↦
      FreeGroup.map Fin.castSucc (OB.boundaryLoops j)
    seifertMatrix := hopfPlumbingMatrix OB.seifertMatrix a s
    intersection_congr := by
      rw [hopfPlumbingMatrix_sub_transpose]
      obtain ⟨P, hP, hcongr⟩ := OB.intersection_congr
      exact exists_congr_sympRadIntersection_sameBoundary hΩ_alt hP hcongr v₀
    monodromy_seifert_compat := fun hV' ↦ by
      have hV : TauCeti.KnotTheory.IsUnimodularSeifertMatrix OB.seifertMatrix :=
        (isUnimodularSeifertMatrix_hopfPlumbingMatrix_iff OB.seifertMatrix a s).mp hV'
      have hconj : freeGroupAbMatrix φ'.toMonoidHom =
          freeGroupAbMatrix (T.toMonoidHom.comp M.toMonoidHom) := by
        ext i j
        have hab : freeGroupAb (r + 1) (φ' (FreeGroup.of j)) =
            freeGroupAb (r + 1) (T (M (FreeGroup.of j))) := by
          change freeGroupAb (r + 1) (t ^ ε * T (M (FreeGroup.of j)) * (t ^ ε)⁻¹) = _
          rw [map_mul, map_mul, map_inv, mul_comm (freeGroupAb (r + 1) (t ^ ε)), mul_assoc,
            mul_inv_cancel, mul_one]
        simp only [freeGroupAbMatrix_apply, MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply]
        rw [hab]
      have hw_ab : Multiplicative.toAdd (freeGroupAb r w) = OB.seifertMatrixᵀ⁻¹ *ᵥ a := by
        have hVT : IsUnit OB.seifertMatrixᵀ.det := by
          rw [Matrix.det_transpose]
          exact TauCeti.KnotTheory.isUnimodularSeifertMatrix_iff.mp hV
        have hm := freeGroupAb_hom_apply OB.monodromy.toMonoidHom w₀.toWord
        rw [OB.monodromy_seifert_compat hV] at hm
        have h1 : Multiplicative.toAdd (freeGroupAb r w) =
            (OB.seifertMatrixᵀ⁻¹ * OB.seifertMatrix) *ᵥ v₀ - v₀ := by
          simp only [w, map_mul, map_inv, toAdd_mul, toAdd_inv, ← sub_eq_add_neg]
          exact congrArg (· - v₀) hm
        rw [h1]
        calc (OB.seifertMatrixᵀ⁻¹ * OB.seifertMatrix) *ᵥ v₀ - v₀
            = OB.seifertMatrixᵀ⁻¹ *ᵥ (OB.seifertMatrix *ᵥ v₀) -
                OB.seifertMatrixᵀ⁻¹ *ᵥ (OB.seifertMatrixᵀ *ᵥ v₀) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.nonsing_inv_mul _ hVT, Matrix.one_mulVec]
          _ = OB.seifertMatrixᵀ⁻¹ *ᵥ a := by rw [← Matrix.mulVec_sub, ← Matrix.sub_mulVec]; rfl
      rw [hconj]
      exact hopfPlumbingMatrix_monodromy_matrix hV a s
        (OB.monodromy_seifert_compat hV) hw_ab w₀ 0 ha_pair
    boundaryLoop_rad := by
      intro j
      rw [hopfPlumbingMatrix_sub_transpose]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have hvec : Multiplicative.toAdd
            (freeGroupAb (r + 1) ((FreeGroup.map Fin.castSucc w₀.toWord)⁻¹ * t)) =
            Fin.lastCases (1 : ℤ) (fun i ↦ -v₀ i) := by
          ext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp [t, v₀, freeGroupAb_map_castSucc_last]
          · simp [t, v₀, freeGroupAb_map_castSucc, Fin.castSucc_ne_last i']
        rw [Fin.lastCases_last]
        change borderSkew Ω a *ᵥ
          Multiplicative.toAdd
            (freeGroupAb (r + 1) ((FreeGroup.map Fin.castSucc w₀.toWord)⁻¹ * t)) = 0
        rw [hvec]; ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.lastCases_last,
          Fin.lastCases_castSucc, Pi.zero_apply]
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · have hdot : (∑ x : Fin r, borderSkew Ω a (Fin.last r) x.castSucc * -v₀ x) =
              a ⬝ᵥ v₀ := by
            simp only [dotProduct]
            exact Finset.sum_congr rfl fun x _ ↦ by simp
          rw [hdot, ha_pair]; simp
        · have hrow : (∑ x : Fin r, borderSkew Ω a i'.castSucc x.castSucc * -v₀ x) =
              -(Ω *ᵥ v₀) i' := by
            simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by simp
          rw [hrow]; simp [a]
      · let c := Multiplicative.toAdd (freeGroupAb r (OB.boundaryLoops j'))
        have hvec : Multiplicative.toAdd
            (freeGroupAb (r + 1) (FreeGroup.map Fin.castSucc (OB.boundaryLoops j'))) =
            Fin.lastCases (0 : ℤ) c := by
          ext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp [freeGroupAb_map_castSucc_last]
          · simp [c, freeGroupAb_map_castSucc]
        rw [Fin.lastCases_castSucc]
        change borderSkew Ω a *ᵥ
          Multiplicative.toAdd
            (freeGroupAb (r + 1) (FreeGroup.map Fin.castSucc (OB.boundaryLoops j'))) = 0
        rw [hvec]
        have hrad : Ω *ᵥ c = 0 := OB.boundaryLoop_rad j'
        have hskew : ∀ x y, Ω x y = -Ω y x :=
          fun x y ↦ congrFun (congrFun (Matrix.isAlternating_iff.mp hΩ_alt).1 y) x
        ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.lastCases_last,
          Fin.lastCases_castSucc, mul_zero, add_zero, Pi.zero_apply]
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · have hdot : (∑ x : Fin r, borderSkew Ω a (Fin.last r) x.castSucc * c x) =
              v₀ ⬝ᵥ (Ω *ᵥ c) := by
            simp only [borderSkew_last_castSucc, a, Matrix.mulVec, dotProduct, Finset.mul_sum,
              ← Finset.sum_neg_distrib, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hskew y x]; ring
          rw [hdot, hrad, dotProduct_zero]
        · have hrow : (∑ x : Fin r, borderSkew Ω a i'.castSucc x.castSucc * c x) =
              (Ω *ᵥ c) i' := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun x _ ↦ by simp
          rw [hrow]; exact congrFun hrad i'
    boundaryLoop_monodromy := by
      intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have hM : M ((FreeGroup.map Fin.castSucc w₀.toWord)⁻¹ * t) =
            (FreeGroup.map Fin.castSucc w₀.toWord)⁻¹ * t := by
          rw [map_mul, map_inv, murasugiExtMonodromy_castSucc, murasugiExtMonodromy_last,
            map_mul, map_inv]
          dsimp only [r, t, w]
          group
        have hT : T ((FreeGroup.map Fin.castSucc w₀.toWord)⁻¹ * t) =
            (FreeGroup.map Fin.castSucc w₀.toWord)⁻¹ * t := by
          rw [map_mul, map_inv, dehnTwistShear_castSucc_toWord s a w₀ (fun _ ↦ rfl),
            dehnTwistShear_last]
          simp [t]
        rw [Fin.lastCases_last, Fin.lastCases_last]
        change MulAut.conj (t ^ ε) (T (M ((FreeGroup.map Fin.castSucc w₀.toWord)⁻¹ * t))) =
          t ^ ε * ((FreeGroup.map Fin.castSucc w₀.toWord)⁻¹ * t) * (t ^ ε)⁻¹
        rw [hM, hT]
        rfl
      · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        change MulAut.conj (t ^ ε) (T (M (FreeGroup.map Fin.castSucc (OB.boundaryLoops j')))) =
          (t ^ ε * T (FreeGroup.map Fin.castSucc (OB.boundaryTwists j'))) *
            FreeGroup.map Fin.castSucc (OB.boundaryLoops j') *
            (t ^ ε * T (FreeGroup.map Fin.castSucc (OB.boundaryTwists j')))⁻¹
        rw [murasugiExtMonodromy_castSucc, OB.boundaryLoop_monodromy j']
        simp only [map_mul, map_inv, MulAut.conj_apply]
        have hd : T (FreeGroup.map Fin.castSucc (OB.boundaryLoops j')) =
            FreeGroup.map Fin.castSucc (OB.boundaryLoops j') := h_disj j'
        rw [hd]
        group }

/-- Canonical boundary-parallel Hopf stabilization (`a = 0`, `w₀ = .one`) shifting `(g, b)` to
`(g, b + 1)` with Seifert matrix `V ⊕ !![s.selfLinking]`. -/
def hopfStabilizationSameBoundaryZero {g k : ℕ} (OB : AbstractOpenBook g k)
    (s : HopfStabilizationSign) : AbstractOpenBook g (k + 1) :=
  hopfStabilizationSameBoundary OB s .one fun _ ↦ by
    rw [AnchoredWord.toWord_one, map_one, toAdd_one, Matrix.mulVec_zero,
      dehnTwistShear_zero_one, MulEquiv.refl_apply]

/-- Distinct-boundary Hopf-band stabilization `(g, b) ↦ (g + 1, b - 1)` merging boundary
component `j₀ : Fin (k + 1)` with the basepoint boundary component along an arc vector `a`
pairing to `1` with `[OB.boundaryLoops j₀]` and with anchored plumbing curve `w₀`. -/
def hopfStabilizationDistinctBoundary {g k : ℕ} (OB : AbstractOpenBook g (k + 1))
    (s : HopfStabilizationSign) (j₀ : Fin (k + 1)) (a : Fin (2 * g + (k + 1)) → ℤ)
    (ha_pair :
      Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) (OB.boundaryLoops j₀)) ⬝ᵥ a = 1)
    (w₀ : AnchoredWord (2 * g + (k + 1)))
    (haw₀ : a ⬝ᵥ Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) w₀.toWord) = 1)
    (hτ_compat : TauCeti.KnotTheory.IsUnimodularSeifertMatrix OB.seifertMatrix →
      Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) (OB.boundaryTwists j₀)) =
        OB.seifertMatrixᵀ⁻¹ *ᵥ a)
    (h_disj : ∀ j : Fin k,
      dehnTwistShear s a w₀ 1
          (FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) =
        FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) :
    AbstractOpenBook (g + 1) k :=
  let r := 2 * g + (k + 1)
  let e₂ : Fin (r + 1) ≃ Fin (2 * (g + 1) + k) := finCongr (by omega)
  let M := murasugiExtMonodromy OB.monodromy (OB.boundaryTwists j₀)
  let T := dehnTwistShear s a w₀ 1
  let φ_pre : FreeGroup (Fin (r + 1)) ≃* FreeGroup (Fin (r + 1)) := M.trans T
  let cong := FreeGroup.freeGroupCongr e₂
  let φ' : FreeGroup (Fin (2 * (g + 1) + k)) ≃* FreeGroup (Fin (2 * (g + 1) + k)) :=
    (cong.symm.trans φ_pre).trans cong
  { monodromy := φ'
    boundaryTwists := fun j ↦
      cong (T (FreeGroup.map Fin.castSucc (OB.boundaryTwists (j₀.succAbove j))))
    boundaryLoops := fun j ↦
      cong (FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j)))
    seifertMatrix := (hopfPlumbingMatrix OB.seifertMatrix a s).submatrix e₂.symm e₂.symm
    intersection_congr := by
      have hsub :
          TauCeti.KnotTheory.seifertIntersection
              ((hopfPlumbingMatrix OB.seifertMatrix a s).submatrix e₂.symm e₂.symm) =
            (borderSkew (TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix) a).submatrix
              e₂.symm e₂.symm := by
        rw [← hopfPlumbingMatrix_sub_transpose OB.seifertMatrix a s]
        ext i j; rfl
      rw [hsub]
      obtain ⟨P, hP, hcongr⟩ := OB.intersection_congr
      exact exists_congr_sympRadIntersection_distinctBoundary hP hcongr
        (OB.boundaryLoop_rad j₀) ha_pair
    monodromy_seifert_compat := fun hV' ↦ by
      have hVplumb : TauCeti.KnotTheory.IsUnimodularSeifertMatrix
          (hopfPlumbingMatrix OB.seifertMatrix a s) := by
        have hV'_back := hV'.submatrix_equiv e₂
        simpa using hV'_back
      have hV : TauCeti.KnotTheory.IsUnimodularSeifertMatrix OB.seifertMatrix :=
        (isUnimodularSeifertMatrix_hopfPlumbingMatrix_iff OB.seifertMatrix a s).mp hVplumb
      have hcompat_pre : freeGroupAbMatrix φ_pre.toMonoidHom =
          (hopfPlumbingMatrix OB.seifertMatrix a s)ᵀ⁻¹ *
            hopfPlumbingMatrix OB.seifertMatrix a s :=
        hopfPlumbingMatrix_monodromy_matrix hV a s (OB.monodromy_seifert_compat hV)
          (hτ_compat hV) w₀ 1 haw₀
      have hre : freeGroupAbMatrix φ'.toMonoidHom =
          (freeGroupAbMatrix φ_pre.toMonoidHom).submatrix e₂.symm e₂.symm := by
        have hhom : φ'.toMonoidHom =
            ((cong.toMonoidHom.comp φ_pre.toMonoidHom).comp cong.symm.toMonoidHom) := rfl
        rw [hhom]
        exact freeGroupAbMatrix_reindex e₂ φ_pre.toMonoidHom
      rw [hre, hcompat_pre]
      let Vp := hopfPlumbingMatrix OB.seifertMatrix a s
      have hVpT : IsUnit Vpᵀ.det := by
        rw [Matrix.det_transpose]
        exact TauCeti.KnotTheory.isUnimodularSeifertMatrix_iff.mp hVplumb
      have hsub_inv : (Vp.submatrix e₂.symm e₂.symm)ᵀ⁻¹ = Vpᵀ⁻¹.submatrix e₂.symm e₂.symm := by
        have hmul : Vpᵀ.submatrix e₂.symm e₂.symm * Vpᵀ⁻¹.submatrix e₂.symm e₂.symm = 1 := by
          have hb : (Vpᵀ * Vpᵀ⁻¹).submatrix e₂.symm e₂.symm = 1 := by
            rw [Matrix.mul_nonsing_inv _ hVpT]
            ext i j; simp [Matrix.one_apply, e₂.symm.apply_eq_iff_eq]
          rw [← hb]
          exact (Matrix.submatrix_mul Vpᵀ Vpᵀ⁻¹ e₂.symm e₂.symm e₂.symm e₂.symm.bijective).symm
        exact Matrix.inv_eq_right_inv hmul
      change _ = (Vp.submatrix e₂.symm e₂.symm)ᵀ⁻¹ * (Vp.submatrix e₂.symm e₂.symm)
      rw [hsub_inv]
      exact Matrix.submatrix_mul Vpᵀ⁻¹ Vp e₂.symm e₂.symm e₂.symm e₂.symm.bijective
    boundaryLoop_rad := by
      intro j
      let Ω : Matrix (Fin r) (Fin r) ℤ := TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix
      have hsub : TauCeti.KnotTheory.seifertIntersection
          ((hopfPlumbingMatrix OB.seifertMatrix a s).submatrix e₂.symm e₂.symm) =
          (borderSkew Ω a).submatrix e₂.symm e₂.symm := by
        rw [← hopfPlumbingMatrix_sub_transpose OB.seifertMatrix a s]; ext i j; rfl
      rw [hsub]
      let j' := j₀.succAbove j
      let c := OB.boundaryLoops j'
      let v := Multiplicative.toAdd (freeGroupAb (r + 1) (FreeGroup.map Fin.castSucc c))
      have hrad : Ω *ᵥ Multiplicative.toAdd (freeGroupAb r c) = 0 := OB.boundaryLoop_rad j'
      have hvec : Multiplicative.toAdd
          (freeGroupAb (2 * (g + 1) + k) (cong (FreeGroup.map Fin.castSucc c))) =
          fun i ↦ v (e₂.symm i) := by ext i; exact freeGroupAb_freeGroupCongr e₂ _ i
      rw [hvec]
      have hlast0 : borderSkew Ω a *ᵥ v = 0 := by
        have hdot0 : a ⬝ᵥ Multiplicative.toAdd (freeGroupAb r c) = 0 := by
          have hlast_T := congrFun (congrArg (fun z ↦ Multiplicative.toAdd (freeGroupAb (r + 1) z))
            (h_disj j)) (Fin.last r)
          rw [freeGroupAb_dehnTwistShear_castSucc_last s a w₀ 1 haw₀,
            freeGroupAb_map_castSucc_last] at hlast_T
          exact (mul_eq_zero.mp hlast_T).resolve_left (by cases s <;> decide)
        ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply]
        rw [show v (Fin.last r) = 0 from freeGroupAb_map_castSucc_last r c, mul_zero, add_zero]
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · have hrow : (∑ x : Fin r, borderSkew Ω a (Fin.last r) x.castSucc * v x.castSucc) =
              -(a ⬝ᵥ Multiplicative.toAdd (freeGroupAb r c)) := by
            simp only [dotProduct, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by simp [v, freeGroupAb_map_castSucc]
          rw [hrow, hdot0, neg_zero]
        · have hrow : (∑ x : Fin r, borderSkew Ω a i'.castSucc x.castSucc * v x.castSucc) =
              (Ω *ᵥ Multiplicative.toAdd (freeGroupAb r c)) i' := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun x _ ↦ by simp [v, freeGroupAb_map_castSucc]
          rw [hrow]; exact congrFun hrad i'
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
      rw [Equiv.sum_comp e₂.symm (fun x ↦ borderSkew Ω a (e₂.symm i) x * v x)]
      exact congrFun hlast0 (e₂.symm i)
    boundaryLoop_monodromy := by
      intro j
      let j' := j₀.succAbove j
      have hsymm : cong.symm (cong (FreeGroup.map Fin.castSucc (OB.boundaryLoops j'))) =
          FreeGroup.map Fin.castSucc (OB.boundaryLoops j') :=
        MulEquiv.symm_apply_apply cong _
      change cong (T (M (cong.symm (cong (FreeGroup.map Fin.castSucc (OB.boundaryLoops j')))))) =
        cong (T (FreeGroup.map Fin.castSucc (OB.boundaryTwists j'))) *
          cong (FreeGroup.map Fin.castSucc (OB.boundaryLoops j')) *
          (cong (T (FreeGroup.map Fin.castSucc (OB.boundaryTwists j'))))⁻¹
      rw [hsymm, murasugiExtMonodromy_castSucc, OB.boundaryLoop_monodromy j']
      simp only [map_mul, map_inv]
      have hd : T (FreeGroup.map Fin.castSucc (OB.boundaryLoops j')) =
          FreeGroup.map Fin.castSucc (OB.boundaryLoops j') := h_disj j
      rw [hd] }

/-! ### Field Projections of Hopf-Band Stabilizations -/

section SameBoundaryProjections

variable {g k : ℕ} (OB : AbstractOpenBook g k) (s : HopfStabilizationSign)
  (w₀ : AnchoredWord (2 * g + k))
  (h_disj : ∀ j : Fin k,
    dehnTwistShear s
        (TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix *ᵥ
          Multiplicative.toAdd (freeGroupAb (2 * g + k) w₀.toWord))
        w₀ 0 (FreeGroup.map Fin.castSucc (OB.boundaryLoops j)) =
      FreeGroup.map Fin.castSucc (OB.boundaryLoops j))

/-- Seifert matrix of `hopfStabilizationSameBoundary`. -/
theorem hopfStabilizationSameBoundary_seifertMatrix :
    (hopfStabilizationSameBoundary OB s w₀ h_disj).seifertMatrix =
      hopfPlumbingMatrix OB.seifertMatrix
        (TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix *ᵥ
          Multiplicative.toAdd (freeGroupAb (2 * g + k) w₀.toWord)) s := by rfl

/-- Monodromy of `hopfStabilizationSameBoundary`. -/
theorem hopfStabilizationSameBoundary_monodromy :
    (hopfStabilizationSameBoundary OB s w₀ h_disj).monodromy =
      ((murasugiExtMonodromy OB.monodromy (OB.monodromy w₀.toWord * w₀.toWord⁻¹)).trans
        (dehnTwistShear s
          (TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix *ᵥ
            Multiplicative.toAdd (freeGroupAb (2 * g + k) w₀.toWord)) w₀ 0)).trans
        (MulAut.conj (FreeGroup.of (Fin.last (2 * g + k)) ^ s.selfLinking)) := by rfl

/-- Boundary-arc twist relators of `hopfStabilizationSameBoundary`. -/
theorem hopfStabilizationSameBoundary_boundaryTwists :
    (hopfStabilizationSameBoundary OB s w₀ h_disj).boundaryTwists =
      Fin.lastCases (FreeGroup.of (Fin.last (2 * g + k)) ^ s.selfLinking) fun j ↦
        FreeGroup.of (Fin.last (2 * g + k)) ^ s.selfLinking *
          dehnTwistShear s
            (TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix *ᵥ
              Multiplicative.toAdd (freeGroupAb (2 * g + k) w₀.toWord)) w₀ 0
            (FreeGroup.map Fin.castSucc (OB.boundaryTwists j)) := by rfl

/-- Boundary-component loops of `hopfStabilizationSameBoundary`. -/
theorem hopfStabilizationSameBoundary_boundaryLoops :
    (hopfStabilizationSameBoundary OB s w₀ h_disj).boundaryLoops =
      Fin.lastCases
        ((FreeGroup.map Fin.castSucc w₀.toWord)⁻¹ * FreeGroup.of (Fin.last (2 * g + k)))
        fun j ↦ FreeGroup.map Fin.castSucc (OB.boundaryLoops j) := by rfl

end SameBoundaryProjections

section SameBoundaryZeroProjections

variable {g k : ℕ} (OB : AbstractOpenBook g k) (s : HopfStabilizationSign)

/-- Seifert matrix of `hopfStabilizationSameBoundaryZero`. -/
theorem hopfStabilizationSameBoundaryZero_seifertMatrix :
    (hopfStabilizationSameBoundaryZero OB s).seifertMatrix =
      hopfPlumbingMatrix OB.seifertMatrix 0 s := by
  have ha0 : TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix *ᵥ
      Multiplicative.toAdd (freeGroupAb (2 * g + k) (AnchoredWord.one : AnchoredWord _).toWord) =
      0 := by rw [AnchoredWord.toWord_one, map_one, toAdd_one, Matrix.mulVec_zero]
  rw [hopfStabilizationSameBoundaryZero, hopfStabilizationSameBoundary_seifertMatrix, ha0]

/-- Monodromy of `hopfStabilizationSameBoundaryZero`. -/
theorem hopfStabilizationSameBoundaryZero_monodromy :
    (hopfStabilizationSameBoundaryZero OB s).monodromy =
      (murasugiExtMonodromy OB.monodromy 1).trans
        (MulAut.conj (FreeGroup.of (Fin.last (2 * g + k)) ^ s.selfLinking)) := by
  rw [hopfStabilizationSameBoundaryZero, hopfStabilizationSameBoundary_monodromy]
  ext x
  simp only [AnchoredWord.toWord_one, map_one, inv_one, mul_one, toAdd_one, Matrix.mulVec_zero,
    dehnTwistShear_zero_one, MulEquiv.trans_apply, MulEquiv.refl_apply]

/-- Boundary-arc twist relators of `hopfStabilizationSameBoundaryZero`. -/
theorem hopfStabilizationSameBoundaryZero_boundaryTwists :
    (hopfStabilizationSameBoundaryZero OB s).boundaryTwists =
      Fin.lastCases (FreeGroup.of (Fin.last (2 * g + k)) ^ s.selfLinking) fun j ↦
        FreeGroup.of (Fin.last (2 * g + k)) ^ s.selfLinking *
          FreeGroup.map Fin.castSucc (OB.boundaryTwists j) := by
  rw [hopfStabilizationSameBoundaryZero, hopfStabilizationSameBoundary_boundaryTwists]
  simp only [AnchoredWord.toWord_one, map_one, toAdd_one, Matrix.mulVec_zero,
    dehnTwistShear_zero_one, MulEquiv.refl_apply]

/-- Boundary-component loops of `hopfStabilizationSameBoundaryZero`. -/
theorem hopfStabilizationSameBoundaryZero_boundaryLoops :
    (hopfStabilizationSameBoundaryZero OB s).boundaryLoops =
      Fin.lastCases (FreeGroup.of (Fin.last (2 * g + k)))
        fun j ↦ FreeGroup.map Fin.castSucc (OB.boundaryLoops j) := by
  rw [hopfStabilizationSameBoundaryZero, hopfStabilizationSameBoundary_boundaryLoops]
  simp only [AnchoredWord.toWord_one, map_one, inv_one, one_mul]

end SameBoundaryZeroProjections

section DistinctBoundaryProjections

variable {g k : ℕ} (OB : AbstractOpenBook g (k + 1)) (s : HopfStabilizationSign)
  (j₀ : Fin (k + 1)) (a : Fin (2 * g + (k + 1)) → ℤ)
  (ha_pair :
    Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) (OB.boundaryLoops j₀)) ⬝ᵥ a = 1)
  (w₀ : AnchoredWord (2 * g + (k + 1)))
  (haw₀ : a ⬝ᵥ Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) w₀.toWord) = 1)
  (hτ_compat : TauCeti.KnotTheory.IsUnimodularSeifertMatrix OB.seifertMatrix →
    Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) (OB.boundaryTwists j₀)) =
      OB.seifertMatrixᵀ⁻¹ *ᵥ a)
  (h_disj : ∀ j : Fin k,
    dehnTwistShear s a w₀ 1
        (FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) =
      FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j)))

/-- Seifert matrix of `hopfStabilizationDistinctBoundary`. -/
theorem hopfStabilizationDistinctBoundary_seifertMatrix :
    (hopfStabilizationDistinctBoundary OB s j₀ a ha_pair w₀ haw₀ hτ_compat h_disj).seifertMatrix =
      (hopfPlumbingMatrix OB.seifertMatrix a s).submatrix
        (finCongr (show 2 * g + (k + 1) + 1 = 2 * (g + 1) + k by omega)).symm
        (finCongr (show 2 * g + (k + 1) + 1 = 2 * (g + 1) + k by omega)).symm := by rfl

/-- Monodromy of `hopfStabilizationDistinctBoundary`. -/
theorem hopfStabilizationDistinctBoundary_monodromy :
    (hopfStabilizationDistinctBoundary OB s j₀ a ha_pair w₀ haw₀ hτ_compat h_disj).monodromy =
      let cong := FreeGroup.freeGroupCongr
        (finCongr (show 2 * g + (k + 1) + 1 = 2 * (g + 1) + k by omega))
      (cong.symm.trans ((murasugiExtMonodromy OB.monodromy (OB.boundaryTwists j₀)).trans
        (dehnTwistShear s a w₀ 1))).trans cong := by rfl

/-- Boundary-arc twist relators of `hopfStabilizationDistinctBoundary`. -/
theorem hopfStabilizationDistinctBoundary_boundaryTwists :
    (hopfStabilizationDistinctBoundary OB s j₀ a ha_pair w₀ haw₀ hτ_compat h_disj).boundaryTwists =
      fun j ↦ FreeGroup.freeGroupCongr
        (finCongr (show 2 * g + (k + 1) + 1 = 2 * (g + 1) + k by omega))
        (dehnTwistShear s a w₀ 1
          (FreeGroup.map Fin.castSucc (OB.boundaryTwists (j₀.succAbove j)))) := by rfl

/-- Boundary-component loops of `hopfStabilizationDistinctBoundary`. -/
theorem hopfStabilizationDistinctBoundary_boundaryLoops :
    (hopfStabilizationDistinctBoundary OB s j₀ a ha_pair w₀ haw₀ hτ_compat h_disj).boundaryLoops =
      fun j ↦ FreeGroup.freeGroupCongr
        (finCongr (show 2 * g + (k + 1) + 1 = 2 * (g + 1) + k by omega))
        (FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) := by rfl

end DistinctBoundaryProjections

/-! ### Preservation of `π₁(M)` Under Both Stabilization Topologies -/

/-- Canonical isomorphism `π₁(M(S(OB))) ≃* π₁(M(OB))` for same-boundary Hopf-band stabilization. -/
def hopfStabilizationSameBoundaryPi1Equiv {g k : ℕ} (OB : AbstractOpenBook g k)
    (s : HopfStabilizationSign) (w₀ : AnchoredWord (2 * g + k))
    (h_disj : ∀ j : Fin k,
      dehnTwistShear s
          (TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix *ᵥ
            Multiplicative.toAdd (freeGroupAb (2 * g + k) w₀.toWord))
          w₀ 0 (FreeGroup.map Fin.castSucc (OB.boundaryLoops j)) =
        FreeGroup.map Fin.castSucc (OB.boundaryLoops j)) :
    abstractOpenBookPi1 (hopfStabilizationSameBoundary OB s w₀ h_disj) ≃*
      abstractOpenBookPi1 OB := by
  let r := 2 * g + k
  let OB' := hopfStabilizationSameBoundary OB s w₀ h_disj
  let a := TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix *ᵥ
    Multiplicative.toAdd (freeGroupAb r w₀.toWord)
  let w := OB.monodromy w₀.toWord * w₀.toWord⁻¹
  let t : FreeGroup (Fin (r + 1)) := FreeGroup.of (Fin.last r)
  let ε := s.selfLinking
  let M := murasugiExtMonodromy OB.monodromy w
  let T := dehnTwistShear s a w₀ 0
  let ι : FreeGroup (Fin r) →* FreeGroup (Fin (r + 1)) := FreeGroup.map Fin.castSucc
  let q : FreeGroup (Fin (2 * g + k)) →* abstractOpenBookPi1 OB :=
    QuotientGroup.mk' (abstractOpenBookRelSubgroup OB)
  let q' : FreeGroup (Fin (2 * g + (k + 1))) →* abstractOpenBookPi1 OB' :=
    QuotientGroup.mk' (abstractOpenBookRelSubgroup OB')
  have htw_last : OB'.boundaryTwists (Fin.last k) = t ^ ε := by
    rw [hopfStabilizationSameBoundary_boundaryTwists]; exact Fin.lastCases_last
  have htw_cast : ∀ j : Fin k,
      OB'.boundaryTwists j.castSucc = t ^ ε * T (ι (OB.boundaryTwists j)) := fun j ↦ by
    rw [hopfStabilizationSameBoundary_boundaryTwists]; exact Fin.lastCases_castSucc j
  have ht_ker : t ∈ abstractOpenBookRelSubgroup OB' := by
    have hpow : t ^ ε ∈ abstractOpenBookRelSubgroup OB' :=
      Subgroup.subset_normalClosure (Or.inr ⟨Fin.last k, htw_last⟩)
    cases s with
    | pos =>
      have hpos : t⁻¹ ∈ abstractOpenBookRelSubgroup OB' := by simpa [ε] using hpow
      simpa using (abstractOpenBookRelSubgroup OB').inv_mem hpos
    | neg => simpa [ε] using hpow
  have : (abstractOpenBookRelSubgroup OB').Normal := abstractOpenBookRelSubgroup_normal OB'
  have hqt : q' t = 1 := (QuotientGroup.eq_one_iff _).mpr ht_ker
  have hq'_T : ∀ z : FreeGroup (Fin (r + 1)), q' (T z) = q' z :=
    hom_dehnTwistShear_eq_of_last_eq_one q' hqt s a w₀ 0
  have hι_le : abstractOpenBookRelSubgroup OB ≤ (abstractOpenBookRelSubgroup OB').comap ι := by
    have : ((abstractOpenBookRelSubgroup OB').comap ι).Normal :=
      (abstractOpenBookRelSubgroup_normal OB').comap ι
    refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
    change ι y ∈ abstractOpenBookRelSubgroup OB'
    rcases hy with ⟨u, rfl⟩ | ⟨j, rfl⟩
    · have hqrel : q' (OB'.monodromy (ι u) * (ι u)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl ⟨ι u, rfl⟩))
      have hqeq : q' (OB'.monodromy (ι u) * (ι u)⁻¹) = q' (ι (OB.monodromy u * u⁻¹)) := by
        change q' (t ^ ε * T (M (ι u)) * (t ^ ε)⁻¹ * (ι u)⁻¹) = _
        simp only [map_mul, map_inv, map_zpow, hqt, _root_.one_zpow, one_mul, inv_one, mul_one,
          hq'_T, M, ι, murasugiExtMonodromy_castSucc]
      rw [hqeq] at hqrel; exact (QuotientGroup.eq_one_iff _).mp hqrel
    · have hqrel : q' (OB'.boundaryTwists j.castSucc) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr ⟨j.castSucc, rfl⟩))
      have hqeq : q' (OB'.boundaryTwists j.castSucc) = q' (ι (OB.boundaryTwists j)) := by
        rw [htw_cast j]; simp [map_mul, map_zpow, hqt, hq'_T]
      rw [hqeq] at hqrel; exact (QuotientGroup.eq_one_iff _).mp hqrel
  have hp_le :
      abstractOpenBookRelSubgroup OB' ≤ (abstractOpenBookRelSubgroup OB).comap (dropLastHom r) := by
    have : ((abstractOpenBookRelSubgroup OB).comap (dropLastHom r)).Normal :=
      (abstractOpenBookRelSubgroup_normal OB).comap (dropLastHom r)
    refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
    change dropLastHom r y ∈ abstractOpenBookRelSubgroup OB
    rcases hy with ⟨u, rfl⟩ | ⟨j, rfl⟩
    · have hqM : ∀ v : FreeGroup (Fin (r + 1)),
          q (dropLastHom r (M v)) = q (OB.monodromy (dropLastHom r v)) := by
        intro v
        induction v using FreeGroup.induction_on with
        | one => simp
        | inv_of x ih => simp [map_inv, ih]
        | mul x y ihx ihy => simp [map_mul, ihx, ihy]
        | of x =>
          refine Fin.lastCases ?_ (fun i ↦ ?_) x
          · rw [murasugiExtMonodromy_last, map_mul, dropLastHom_castSucc, dropLastHom_last,
              mul_one, map_one, map_one]
            exact (QuotientGroup.eq_one_iff _).mpr
              (Subgroup.subset_normalClosure (Or.inl ⟨w₀.toWord, rfl⟩))
          · have hm : M (FreeGroup.of i.castSucc) = ι (OB.monodromy (FreeGroup.of i)) :=
              murasugiExtMonodromy_castSucc OB.monodromy w (FreeGroup.of i)
            have hd : dropLastHom r (FreeGroup.of i.castSucc) = FreeGroup.of i := by
              simpa using dropLastHom_castSucc (FreeGroup.of i)
            rw [hm, dropLastHom_castSucc, hd]
      have hqeq : q (dropLastHom r (OB'.monodromy u * u⁻¹)) =
          q (OB.monodromy (dropLastHom r u) * (dropLastHom r u)⁻¹) := by
        change q (dropLastHom r (t ^ ε * T (M u) * (t ^ ε)⁻¹ * u⁻¹)) = _
        simp only [map_mul, map_inv, map_zpow, t, T, dropLastHom_last, _root_.one_zpow, one_mul,
          inv_one, mul_one, dropLastHom_dehnTwistShear, hqM]
      have hrel1 : q (OB.monodromy (dropLastHom r u) * (dropLastHom r u)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.subset_normalClosure (Or.inl ⟨dropLastHom r u, rfl⟩))
      exact (QuotientGroup.eq_one_iff _).mp (hqeq.trans hrel1)
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · rw [htw_last]; simp [t, dropLastHom_last]
      · rw [htw_cast j']
        simp only [map_mul, map_zpow, t, T, ι, dropLastHom_last, _root_.one_zpow, one_mul,
          dropLastHom_dehnTwistShear, dropLastHom_castSucc]
        exact Subgroup.subset_normalClosure (Or.inr ⟨j', rfl⟩)
  let fwd : abstractOpenBookPi1 OB' →* abstractOpenBookPi1 OB :=
    QuotientGroup.lift (abstractOpenBookRelSubgroup OB') (q.comp (dropLastHom r)) fun z hz ↦
      (QuotientGroup.eq_one_iff _).mpr (hp_le hz)
  let inv : abstractOpenBookPi1 OB →* abstractOpenBookPi1 OB' :=
    QuotientGroup.lift (abstractOpenBookRelSubgroup OB) (q'.comp ι) fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr (hι_le hx)
  exact
    { toFun := fwd, invFun := inv, map_mul' := fwd.map_mul
      left_inv := fun g' ↦ QuotientGroup.induction_on g' fun z ↦
        hom_eq_comp_dropLast_of_last_eq_one q' hqt z
      right_inv := fun g0 ↦ QuotientGroup.induction_on g0 fun x ↦ by
        change q (dropLastHom r (ι x)) = q x; rw [dropLastHom_castSucc] }

/-- Canonical isomorphism `π₁(M(S(OB))) ≃* π₁(M(OB))` for distinct-boundary Hopf-band
stabilization whenever the plumbing-transverse word `w₀` is fixed by `OB.monodromy`. -/
def hopfStabilizationDistinctBoundaryPi1Equiv {g k : ℕ} (OB : AbstractOpenBook g (k + 1))
    (s : HopfStabilizationSign) (j₀ : Fin (k + 1)) (a : Fin (2 * g + (k + 1)) → ℤ)
    (ha_pair :
      Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) (OB.boundaryLoops j₀)) ⬝ᵥ a = 1)
    (w₀ : AnchoredWord (2 * g + (k + 1)))
    (haw₀ : a ⬝ᵥ Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) w₀.toWord) = 1)
    (hw₀_fix : OB.monodromy w₀.toWord = w₀.toWord)
    (hτ_compat : TauCeti.KnotTheory.IsUnimodularSeifertMatrix OB.seifertMatrix →
      Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) (OB.boundaryTwists j₀)) =
        OB.seifertMatrixᵀ⁻¹ *ᵥ a)
    (h_disj : ∀ j : Fin k,
      dehnTwistShear s a w₀ 1
          (FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) =
        FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) :
    abstractOpenBookPi1
        (hopfStabilizationDistinctBoundary OB s j₀ a ha_pair w₀ haw₀ hτ_compat h_disj) ≃*
      abstractOpenBookPi1 OB := by
  let r := 2 * g + (k + 1)
  let e₂ : Fin (r + 1) ≃ Fin (2 * (g + 1) + k) := finCongr (by omega)
  let OB' := hopfStabilizationDistinctBoundary OB s j₀ a ha_pair w₀ haw₀ hτ_compat h_disj
  let M := murasugiExtMonodromy OB.monodromy (OB.boundaryTwists j₀)
  let T := dehnTwistShear s a w₀ 1
  let cong := FreeGroup.freeGroupCongr e₂
  let t : FreeGroup (Fin (r + 1)) := FreeGroup.of (Fin.last r)
  let ι : FreeGroup (Fin r) →* FreeGroup (Fin (2 * (g + 1) + k)) :=
    cong.toMonoidHom.comp (FreeGroup.map Fin.castSucc)
  let p : FreeGroup (Fin (2 * (g + 1) + k)) →* FreeGroup (Fin r) :=
    (dropLastHom r).comp cong.symm.toMonoidHom
  let q : FreeGroup (Fin r) →* abstractOpenBookPi1 OB :=
    QuotientGroup.mk' (abstractOpenBookRelSubgroup OB)
  let q' : FreeGroup (Fin (2 * (g + 1) + k)) →* abstractOpenBookPi1 OB' :=
    QuotientGroup.mk' (abstractOpenBookRelSubgroup OB')
  have ht_ker : cong t ∈ abstractOpenBookRelSubgroup OB' := by
    let xw := cong (FreeGroup.map Fin.castSucc w₀.toWord)
    have hrel : OB'.monodromy xw * xw⁻¹ ∈ abstractOpenBookRelSubgroup OB' :=
      Subgroup.subset_normalClosure (Or.inl ⟨xw, rfl⟩)
    have hmon_xw : OB'.monodromy xw = xw * cong t ^ (-s.selfLinking) := by
      have hsymm : cong.symm xw = FreeGroup.map Fin.castSucc w₀.toWord :=
        MulEquiv.symm_apply_apply cong _
      change cong (T (M (cong.symm xw))) = _
      rw [hsymm, murasugiExtMonodromy_castSucc, hw₀_fix,
        dehnTwistShear_castSucc_toWord s a w₀ (fun hc ↦ by
          rw [hc, AnchoredWord.toWord_one, map_one, toAdd_one, dotProduct_zero] at haw₀
          exact absurd haw₀ (by decide))]
      simp only [map_mul, map_zpow, mul_one, xw, t]
      rfl
    rw [hmon_xw, mul_assoc] at hrel
    have hconj := (abstractOpenBookRelSubgroup_normal OB').conj_mem _ hrel xw⁻¹
    have hpow' : cong t ^ (-s.selfLinking) ∈ abstractOpenBookRelSubgroup OB' := by
      simpa [mul_assoc] using hconj
    cases s with
    | pos => simpa using hpow'
    | neg =>
      have hneg : (cong t)⁻¹ ∈ abstractOpenBookRelSubgroup OB' := by simpa using hpow'
      simpa using (abstractOpenBookRelSubgroup OB').inv_mem hneg
  have hqt : q' (cong t) = 1 := (QuotientGroup.eq_one_iff _).mpr ht_ker
  have hq'_T : ∀ z : FreeGroup (Fin (r + 1)), q' (cong (T z)) = q' (cong z) :=
    hom_dehnTwistShear_eq_of_last_eq_one (q'.comp cong.toMonoidHom) hqt s a w₀ 1
  have hι_le : abstractOpenBookRelSubgroup OB ≤ (abstractOpenBookRelSubgroup OB').comap ι := by
    have : ((abstractOpenBookRelSubgroup OB').comap ι).Normal :=
      (abstractOpenBookRelSubgroup_normal OB').comap ι
    refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
    change ι y ∈ abstractOpenBookRelSubgroup OB'
    rcases hy with ⟨u, rfl⟩ | ⟨j, rfl⟩
    · have hrel : OB'.monodromy (ι u) * (ι u)⁻¹ ∈ abstractOpenBookRelSubgroup OB' :=
        Subgroup.subset_normalClosure (Or.inl ⟨ι u, rfl⟩)
      have hqrel : q' (OB'.monodromy (ι u) * (ι u)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hrel
      have hsymm : cong.symm (ι u) = FreeGroup.map Fin.castSucc u :=
        MulEquiv.symm_apply_apply cong _
      have hqeq : q' (OB'.monodromy (ι u) * (ι u)⁻¹) = q' (ι (OB.monodromy u * u⁻¹)) := by
        change q' (cong (T (M (cong.symm (ι u)))) * (ι u)⁻¹) = _
        rw [hsymm, murasugiExtMonodromy_castSucc, map_mul, map_inv, hq'_T]
        simp [ι, map_mul, map_inv]
      rw [hqeq] at hqrel
      exact (QuotientGroup.eq_one_iff _).mp hqrel
    · by_cases hj : j = j₀
      · subst hj
        have hqrel : q' (OB'.monodromy (cong t) * (cong t)⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl ⟨cong t, rfl⟩))
        have hsymm : cong.symm (cong t) = t := MulEquiv.symm_apply_apply cong t
        have hqeq : q' (OB'.monodromy (cong t) * (cong t)⁻¹) =
            q' (ι (OB.boundaryTwists j)) := by
          change q' (cong (T (M (cong.symm (cong t)))) * (cong t)⁻¹) = _
          rw [hsymm, show M t = FreeGroup.map Fin.castSucc (OB.boundaryTwists j) * t from
            murasugiExtMonodromy_last _ _]
          simp only [map_mul, map_inv, hq'_T, hqt, mul_one, inv_one, ι, MonoidHom.comp_apply,
            MulEquiv.coe_toMonoidHom]
        rw [hqeq] at hqrel; exact (QuotientGroup.eq_one_iff _).mp hqrel
      · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
        subst hj'
        have hqrel : q' (OB'.boundaryTwists j') = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr ⟨j', rfl⟩))
        have hqeq : q' (OB'.boundaryTwists j') =
            q' (ι (OB.boundaryTwists (j₀.succAbove j'))) := by
          change q' (cong (T (FreeGroup.map Fin.castSucc
            (OB.boundaryTwists (j₀.succAbove j'))))) = _
          rw [hq'_T]; rfl
        rw [hqeq] at hqrel; exact (QuotientGroup.eq_one_iff _).mp hqrel
  have hp_le : abstractOpenBookRelSubgroup OB' ≤ (abstractOpenBookRelSubgroup OB).comap p := by
    have : ((abstractOpenBookRelSubgroup OB).comap p).Normal :=
      (abstractOpenBookRelSubgroup_normal OB).comap p
    refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
    change p y ∈ abstractOpenBookRelSubgroup OB
    rcases hy with ⟨u, rfl⟩ | ⟨j, rfl⟩
    · have hqM : ∀ v : FreeGroup (Fin (r + 1)),
          q (dropLastHom r (M v)) = q (OB.monodromy (dropLastHom r v)) := by
        intro v
        induction v using FreeGroup.induction_on with
        | one => simp
        | inv_of x ih => simp [map_inv, ih]
        | mul x y ihx ihy => simp [map_mul, ihx, ihy]
        | of x =>
          refine Fin.lastCases ?_ (fun i ↦ ?_) x
          · rw [murasugiExtMonodromy_last, map_mul, dropLastHom_castSucc, dropLastHom_last,
              mul_one, map_one, map_one]
            exact (QuotientGroup.eq_one_iff _).mpr
              (Subgroup.subset_normalClosure (Or.inr ⟨j₀, rfl⟩))
          · have hm : M (FreeGroup.of i.castSucc) =
                FreeGroup.map Fin.castSucc (OB.monodromy (FreeGroup.of i)) :=
              murasugiExtMonodromy_castSucc OB.monodromy (OB.boundaryTwists j₀) (FreeGroup.of i)
            have hd : dropLastHom r (FreeGroup.of i.castSucc) = FreeGroup.of i := by
              simpa using dropLastHom_castSucc (FreeGroup.of i)
            rw [hm, dropLastHom_castSucc, hd]
      have hsymm : cong.symm (cong (T (M (cong.symm u)))) = T (M (cong.symm u)) :=
        MulEquiv.symm_apply_apply cong _
      have hqeq : q (p (OB'.monodromy u * u⁻¹)) =
          q (OB.monodromy (p u) * (p u)⁻¹) := by
        change q (dropLastHom r (cong.symm (cong (T (M (cong.symm u))) * u⁻¹))) = _
        rw [map_mul, map_inv, hsymm, map_mul, map_inv, dropLastHom_dehnTwistShear, map_mul,
          map_inv, hqM]
        simp [p]
      have hrel1 : q (OB.monodromy (p u) * (p u)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl ⟨p u, rfl⟩))
      exact (QuotientGroup.eq_one_iff _).mp (hqeq.trans hrel1)
    · have hsymm : cong.symm (cong (T (FreeGroup.map Fin.castSucc
          (OB.boundaryTwists (j₀.succAbove j))))) =
          T (FreeGroup.map Fin.castSucc (OB.boundaryTwists (j₀.succAbove j))) :=
        MulEquiv.symm_apply_apply cong _
      change dropLastHom r (cong.symm (cong (T (FreeGroup.map Fin.castSucc
        (OB.boundaryTwists (j₀.succAbove j)))))) ∈ _
      rw [hsymm, dropLastHom_dehnTwistShear, dropLastHom_castSucc]
      exact Subgroup.subset_normalClosure (Or.inr ⟨j₀.succAbove j, rfl⟩)
  let fwd : abstractOpenBookPi1 OB' →* abstractOpenBookPi1 OB :=
    QuotientGroup.lift (abstractOpenBookRelSubgroup OB') (q.comp p) fun z hz ↦
      (QuotientGroup.eq_one_iff _).mpr (hp_le hz)
  let inv : abstractOpenBookPi1 OB →* abstractOpenBookPi1 OB' :=
    QuotientGroup.lift (abstractOpenBookRelSubgroup OB) (q'.comp ι) fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr (hι_le hx)
  exact
    { toFun := fwd, invFun := inv, map_mul' := fwd.map_mul
      left_inv := fun g' ↦ QuotientGroup.induction_on g' fun z ↦ by
        change q' (ι (p z)) = q' z
        simpa [ι, p] using
          hom_eq_comp_dropLast_of_last_eq_one (q'.comp cong.toMonoidHom) hqt (cong.symm z)
      right_inv := fun g0 ↦ QuotientGroup.induction_on g0 fun x ↦ by
        have hsymm : cong.symm (cong (FreeGroup.map Fin.castSucc x)) =
            FreeGroup.map Fin.castSucc x := MulEquiv.symm_apply_apply cong _
        change q (dropLastHom r (cong.symm (cong (FreeGroup.map Fin.castSucc x)))) = q x
        rw [hsymm, dropLastHom_castSucc] }

/-! ### Invariant Laws and Sign-Dependence of Stabilized Monodromies -/

/-- Determinant flip/preservation law for `hopfStabilizationSameBoundary`:
positive stabilization negates `det(V)`, while negative stabilization preserves `det(V)`. -/
@[simp] theorem hopfStabilizationSameBoundary_seifertDet {g k : ℕ} (OB : AbstractOpenBook g k)
    (s : HopfStabilizationSign) (w₀ : AnchoredWord (2 * g + k))
    (h_disj : ∀ j : Fin k,
      dehnTwistShear s
          (TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix *ᵥ
            Multiplicative.toAdd (freeGroupAb (2 * g + k) w₀.toWord))
          w₀ 0 (FreeGroup.map Fin.castSucc (OB.boundaryLoops j)) =
        FreeGroup.map Fin.castSucc (OB.boundaryLoops j)) :
    abstractOpenBookSeifertDet (hopfStabilizationSameBoundary OB s w₀ h_disj) =
      abstractOpenBookSeifertDet OB * s.selfLinking :=
  det_hopfPlumbingMatrix _ _ _

private theorem seifertMatrix_sameBoundaryZero {g k : ℕ} (OB : AbstractOpenBook g k)
    (s : HopfStabilizationSign) :
    (hopfStabilizationSameBoundaryZero OB s).seifertMatrix =
      (Matrix.fromBlocks OB.seifertMatrix 0 0
          (Matrix.of fun (_ _ : Fin 1) ↦ s.selfLinking)).submatrix
        (finSumFinEquiv : Fin (2 * g + k) ⊕ Fin 1 ≃ Fin (2 * g + (k + 1))).symm
        (finSumFinEquiv : Fin (2 * g + k) ⊕ Fin 1 ≃ Fin (2 * g + (k + 1))).symm := by
  rw [hopfStabilizationSameBoundaryZero_seifertMatrix, hopfPlumbingMatrix_zero]

/-- Splitting of `abstractOpenBookKnotDet` under `hopfStabilizationSameBoundaryZero`:
multiplying by the Hopf-link determinant `2`. -/
@[simp] theorem hopfStabilizationSameBoundaryZero_knotDet {g k : ℕ} (OB : AbstractOpenBook g k)
    (s : HopfStabilizationSign) :
    abstractOpenBookKnotDet (hopfStabilizationSameBoundaryZero OB s) =
      2 * abstractOpenBookKnotDet OB := by
  unfold abstractOpenBookKnotDet
  rw [seifertMatrix_sameBoundaryZero, TauCeti.KnotTheory.knotDeterminant_submatrix_equiv,
    TauCeti.KnotTheory.knotDeterminant_fromBlocks_zero]
  have hW :
      TauCeti.KnotTheory.knotDeterminant (Matrix.of fun (_ _ : Fin 1) ↦ s.selfLinking) = 2 := by
    rw [TauCeti.KnotTheory.knotDeterminant_eq_natAbs_det_add_transpose, Matrix.det_fin_one]
    cases s <;> decide
  rw [hW, mul_comm]

/-- Splitting of `abstractOpenBookAlexander` under `hopfStabilizationSameBoundaryZero` on a
connected-binding page (`k = 0`): multiplies by `1 - T` (`s = .pos`) or `T - 1` (`s = .neg`). -/
theorem hopfStabilizationSameBoundaryZero_alexander {g : ℕ} (OB : AbstractOpenBook g 0)
    (s : HopfStabilizationSign) :
    abstractOpenBookAlexander (hopfStabilizationSameBoundaryZero OB s) =
      abstractOpenBookAlexander OB *
        TauCeti.KnotTheory.alexander (Matrix.of fun (_ _ : Fin 1) ↦ s.selfLinking) := by
  let W : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ s.selfLinking
  let e : Fin (2 * g + 0) ⊕ Fin 1 ≃ Fin (2 * g + 1) := finSumFinEquiv
  have halex_sub : TauCeti.KnotTheory.alexander
      ((Matrix.fromBlocks OB.seifertMatrix 0 0 W).submatrix e.symm e.symm) =
      TauCeti.KnotTheory.alexander (Matrix.fromBlocks OB.seifertMatrix 0 0 W) := by
    rw [TauCeti.KnotTheory.alexander_def, TauCeti.KnotTheory.alexander_def]
    have hmat : TauCeti.KnotTheory.alexanderMatrix
        ((Matrix.fromBlocks OB.seifertMatrix 0 0 W).submatrix e.symm e.symm) =
        (TauCeti.KnotTheory.alexanderMatrix (Matrix.fromBlocks OB.seifertMatrix 0 0 W)).submatrix
          e.symm e.symm := by
      apply Matrix.ext; intro i j
      simp only [TauCeti.KnotTheory.alexanderMatrix_apply, Matrix.submatrix_apply]
    rw [hmat, Matrix.det_submatrix_equiv_self]
    simp [Fintype.card_sum]
  unfold abstractOpenBookAlexander
  rw [seifertMatrix_sameBoundaryZero, halex_sub]
  exact TauCeti.KnotTheory.alexander_fromBlocks_zero OB.seifertMatrix W (g := g) (by simp)

/-- Murasugi signature shift law for `hopfStabilizationSameBoundaryZero`:
at `ω = -1`, positive stabilization shifts `σ` by `-1` and negative stabilization shifts `σ` by
`+1`. -/
theorem hopfStabilizationSameBoundaryZero_tristramLevine_neg_one {g k : ℕ}
    (OB : AbstractOpenBook g k) (s : HopfStabilizationSign) :
    abstractOpenBookTristramLevine (hopfStabilizationSameBoundaryZero OB s) (-1) =
      abstractOpenBookTristramLevine OB (-1) + s.selfLinking := by
  let W : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ s.selfLinking
  let e : Fin (2 * g + k) ⊕ Fin 1 ≃ Fin (2 * g + (k + 1)) := finSumFinEquiv
  have hseif : (hopfStabilizationSameBoundaryZero OB s).seifertMatrix.map ((↑) : ℤ → ℝ) =
      (Matrix.fromBlocks (OB.seifertMatrix.map ((↑) : ℤ → ℝ)) 0 0
        (W.map ((↑) : ℤ → ℝ))).submatrix e.symm e.symm := by
    rw [seifertMatrix_sameBoundaryZero]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    cases e.symm i <;> cases e.symm j <;> simp [W]
  unfold abstractOpenBookTristramLevine
  rw [hseif, TauCeti.KnotTheory.tristramLevineSignature_submatrix_equiv_self,
    TauCeti.KnotTheory.tristramLevineSignature_fromBlocks_zero]
  simp only [TauCeti.KnotTheory.tristramLevineSignature_neg_one]
  have hW : W.map ((↑) : ℤ → ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ (s.selfLinking : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [W]
  rw [hW, Matrix.signature_diagonal]
  cases s <;> norm_num

/-- Distinct-boundary positive and negative Hopf-band stabilizations produce genuinely distinct
monodromy automorphisms (distinguished by the last homology coordinate on `OB.boundaryLoops j₀`). -/
theorem hopfStabilizationDistinctBoundary_monodromy_pos_ne_neg {g k : ℕ}
    (OB : AbstractOpenBook g (k + 1)) (j₀ : Fin (k + 1)) (a : Fin (2 * g + (k + 1)) → ℤ)
    (ha_pair :
      Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) (OB.boundaryLoops j₀)) ⬝ᵥ a = 1)
    (w₀ : AnchoredWord (2 * g + (k + 1)))
    (haw₀ : a ⬝ᵥ Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) w₀.toWord) = 1)
    (hτ_compat : TauCeti.KnotTheory.IsUnimodularSeifertMatrix OB.seifertMatrix →
      Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) (OB.boundaryTwists j₀)) =
        OB.seifertMatrixᵀ⁻¹ *ᵥ a)
    (h_disj_pos : ∀ j : Fin k,
      dehnTwistShear .pos a w₀ 1
          (FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) =
        FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j)))
    (h_disj_neg : ∀ j : Fin k,
      dehnTwistShear .neg a w₀ 1
          (FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) =
        FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) :
    (hopfStabilizationDistinctBoundary OB .pos j₀ a ha_pair w₀ haw₀ hτ_compat
        h_disj_pos).monodromy ≠
      (hopfStabilizationDistinctBoundary OB .neg j₀ a ha_pair w₀ haw₀ hτ_compat
        h_disj_neg).monodromy := by
  intro heq
  let r := 2 * g + (k + 1)
  let e₂ : Fin (r + 1) ≃ Fin (2 * (g + 1) + k) := finCongr (by omega)
  let cong := FreeGroup.freeGroupCongr e₂
  let x := cong (FreeGroup.map Fin.castSucc (OB.boundaryLoops j₀))
  have hx := congrFun (congrArg (fun φ ↦ Multiplicative.toAdd (freeGroupAb _ (φ x))) heq)
    (e₂ (Fin.last r))
  have hval : ∀ s : HopfStabilizationSign,
      ∀ h_disj,
        Multiplicative.toAdd
          (freeGroupAb (2 * (g + 1) + k)
            ((hopfStabilizationDistinctBoundary OB s j₀ a ha_pair w₀ haw₀ hτ_compat
              h_disj).monodromy x))
          (e₂ (Fin.last r)) = -s.selfLinking := by
    intro s h_disj
    let OB' := hopfStabilizationDistinctBoundary OB s j₀ a ha_pair w₀ haw₀ hτ_compat h_disj
    have hsymm : cong.symm x = FreeGroup.map Fin.castSucc (OB.boundaryLoops j₀) :=
      MulEquiv.symm_apply_apply cong _
    have hmon : OB'.monodromy x =
        cong (dehnTwistShear s a w₀ 1
          (FreeGroup.map Fin.castSucc (OB.monodromy (OB.boundaryLoops j₀)))) := by
      change cong (dehnTwistShear s a w₀ 1
        (murasugiExtMonodromy OB.monodromy (OB.boundaryTwists j₀) (cong.symm x))) = _
      rw [hsymm, murasugiExtMonodromy_castSucc]
    have hloop_ab :
        Multiplicative.toAdd (freeGroupAb r (OB.monodromy (OB.boundaryLoops j₀))) =
          Multiplicative.toAdd (freeGroupAb r (OB.boundaryLoops j₀)) := by
      rw [OB.boundaryLoop_monodromy j₀]
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
      ext i; simp
    rw [hmon, freeGroupAb_freeGroupCongr e₂, e₂.symm_apply_apply,
      freeGroupAb_dehnTwistShear_castSucc_last s a w₀ 1 haw₀, hloop_ab, dotProduct_comm,
      ha_pair, mul_one]
  rw [hval .pos h_disj_pos, hval .neg h_disj_neg] at hx
  exact absurd hx (by decide)

/-! ### Concrete Realizations: Disk, Hopf Annuli, Trefoil, and Figure-Eight -/

/-- Disk open book `(D², id)` on `S³` (`g = 0, b = 1, k = 0`). -/
def abstractOpenBookDisk : AbstractOpenBook 0 0 where
  monodromy := MulEquiv.refl _
  boundaryTwists := Fin.elim0
  boundaryLoops := Fin.elim0
  seifertMatrix := 0
  intersection_congr := ⟨1, by simp, by ext i; exact Fin.elim0 i⟩
  monodromy_seifert_compat := fun _ ↦ by ext i; exact Fin.elim0 i
  boundaryLoop_rad := fun j ↦ Fin.elim0 j
  boundaryLoop_monodromy := fun j ↦ Fin.elim0 j

/-- The disk open book supports the trivial fundamental group `π₁(S³) ≃* PUnit`. -/
def abstractOpenBookDiskPi1Equiv : abstractOpenBookPi1 abstractOpenBookDisk ≃* PUnit where
  toFun _ := PUnit.unit
  invFun _ := 1
  left_inv x := by
    induction x using QuotientGroup.induction_on with | H w =>
      change (1 : abstractOpenBookPi1 abstractOpenBookDisk) = QuotientGroup.mk w
      have hw : w = 1 := by
        induction w using FreeGroup.induction_on with
        | one => rfl
        | of i => exact Fin.elim0 i
        | inv_of i => exact Fin.elim0 i
        | mul a b ha hb => rw [ha, hb, mul_one]
      rw [hw]; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Positive Hopf-annulus open book `(A, T_c)` on `S³` (`g = 0, b = 2, k = 1`). -/
def abstractOpenBookPosHopfAnnulus : AbstractOpenBook 0 1 :=
  hopfStabilizationSameBoundaryZero abstractOpenBookDisk .pos

/-- Negative Hopf-annulus open book `(A, T_c⁻¹)` on `S³` (`g = 0, b = 2, k = 1`). -/
def abstractOpenBookNegHopfAnnulus : AbstractOpenBook 0 1 :=
  hopfStabilizationSameBoundaryZero abstractOpenBookDisk .neg

private theorem hopfAnnulus_seifertMatrix (s : HopfStabilizationSign) :
    (hopfStabilizationSameBoundaryZero abstractOpenBookDisk s).seifertMatrix =
      Matrix.of !![s.selfLinking] := by
  ext i j; fin_cases i; fin_cases j
  rw [hopfStabilizationSameBoundaryZero_seifertMatrix]
  exact hopfPlumbingMatrix_last_last abstractOpenBookDisk.seifertMatrix 0 s

/-- Seifert matrix of `abstractOpenBookPosHopfAnnulus` is `!![-1]`. -/
theorem abstractOpenBookPosHopfAnnulus_seifertMatrix :
    abstractOpenBookPosHopfAnnulus.seifertMatrix = Matrix.of !![(-1 : ℤ)] :=
  hopfAnnulus_seifertMatrix .pos

/-- Seifert matrix of `abstractOpenBookNegHopfAnnulus` is `!![1]`. -/
theorem abstractOpenBookNegHopfAnnulus_seifertMatrix :
    abstractOpenBookNegHopfAnnulus.seifertMatrix = Matrix.of !![(1 : ℤ)] :=
  hopfAnnulus_seifertMatrix .neg

private theorem hopfAnnulus_loop0 (s : HopfStabilizationSign) :
    (hopfStabilizationSameBoundaryZero abstractOpenBookDisk s).boundaryLoops 0 =
      FreeGroup.of 0 := by
  rw [hopfStabilizationSameBoundaryZero_boundaryLoops]; exact Fin.lastCases_last

private theorem hopfAnnulus_twist0 (s : HopfStabilizationSign) :
    (hopfStabilizationSameBoundaryZero abstractOpenBookDisk s).boundaryTwists 0 =
      FreeGroup.of 0 ^ s.selfLinking := by
  rw [hopfStabilizationSameBoundaryZero_boundaryTwists]; exact Fin.lastCases_last

private theorem hopfAnnulus_monodromy_zero (s : HopfStabilizationSign) :
    (hopfStabilizationSameBoundaryZero abstractOpenBookDisk s).monodromy (FreeGroup.of 0) =
      FreeGroup.of 0 := by
  rw [hopfStabilizationSameBoundaryZero_monodromy, MulEquiv.trans_apply]
  change MulAut.conj (FreeGroup.of (Fin.last 0) ^ s.selfLinking)
      (murasugiExtMonodromy abstractOpenBookDisk.monodromy 1 (FreeGroup.of (Fin.last 0))) =
    FreeGroup.of (Fin.last 0)
  rw [murasugiExtMonodromy_last, map_one, one_mul, MulAut.conj_apply]
  cases s <;> group

private theorem hopfAnnulus_tau_compat (s : HopfStabilizationSign)
    (hV : TauCeti.KnotTheory.IsUnimodularSeifertMatrix
      (hopfStabilizationSameBoundaryZero abstractOpenBookDisk s).seifertMatrix) :
    Multiplicative.toAdd
        (freeGroupAb 1
          ((hopfStabilizationSameBoundaryZero abstractOpenBookDisk s).boundaryTwists 0)) =
      (hopfStabilizationSameBoundaryZero abstractOpenBookDisk s).seifertMatrixᵀ⁻¹ *ᵥ ![1] := by
  have hVT : IsUnit
      (hopfStabilizationSameBoundaryZero abstractOpenBookDisk s).seifertMatrixᵀ.det := by
    rw [Matrix.det_transpose]; exact TauCeti.KnotTheory.isUnimodularSeifertMatrix_iff.mp hV
  have hmul : (hopfStabilizationSameBoundaryZero abstractOpenBookDisk s).seifertMatrixᵀ *ᵥ
      ![s.selfLinking] = ![1] := by
    rw [hopfAnnulus_seifertMatrix]; ext i; fin_cases i; cases s <;> decide
  have hinv : (hopfStabilizationSameBoundaryZero abstractOpenBookDisk s).seifertMatrixᵀ⁻¹ *ᵥ ![1] =
      ![s.selfLinking] := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hVT, Matrix.one_mulVec]
  rw [hinv, hopfAnnulus_twist0]; ext i; fin_cases i; simp

/-- Genus-`1` right-handed trefoil open book on `S³` (`g = 1, b = 1, k = 0`), obtained by positive
distinct-boundary Hopf plumbing on `abstractOpenBookPosHopfAnnulus`. -/
def abstractOpenBookTrefoil : AbstractOpenBook 1 0 :=
  hopfStabilizationDistinctBoundary abstractOpenBookPosHopfAnnulus .pos 0 ![1]
    (by simp [abstractOpenBookPosHopfAnnulus, hopfAnnulus_loop0])
    (AnchoredWord.tail 0 1)
    (by simp)
    (hopfAnnulus_tau_compat .pos)
    (fun j ↦ Fin.elim0 j)

/-- Genus-`1` figure-eight open book on `S³` (`g = 1, b = 1, k = 0`), obtained by positive
distinct-boundary Hopf plumbing on `abstractOpenBookNegHopfAnnulus`. -/
def abstractOpenBookFigureEight : AbstractOpenBook 1 0 :=
  hopfStabilizationDistinctBoundary abstractOpenBookNegHopfAnnulus .pos 0 ![1]
    (by simp [abstractOpenBookNegHopfAnnulus, hopfAnnulus_loop0])
    (AnchoredWord.tail 0 1)
    (by simp)
    (hopfAnnulus_tau_compat .neg)
    (fun j ↦ Fin.elim0 j)

private theorem hopfPlumbingMatrix_fin1_apply (V : Matrix (Fin 1) (Fin 1) ℤ) (c : ℤ)
    (s : HopfStabilizationSign) :
    hopfPlumbingMatrix V ![c] s = Matrix.of !![V 0 0, c; 0, s.selfLinking] := by
  ext i j; fin_cases i <;> fin_cases j
  · exact hopfPlumbingMatrix_castSucc_castSucc V ![c] s 0 0
  · exact hopfPlumbingMatrix_castSucc_last V ![c] s 0
  · exact hopfPlumbingMatrix_last_castSucc V ![c] s 0
  · exact hopfPlumbingMatrix_last_last V ![c] s

/-- `abstractOpenBookTrefoil` realizes the canonical trefoil Seifert matrix
`TauCeti.KnotTheory.trefoilSeifertMatrix = !![-1, 1; 0, -1]`. -/
theorem abstractOpenBookTrefoil_seifertMatrix :
    abstractOpenBookTrefoil.seifertMatrix = TauCeti.KnotTheory.trefoilSeifertMatrix := by
  ext i j
  change hopfPlumbingMatrix abstractOpenBookPosHopfAnnulus.seifertMatrix ![1] .pos i j = _
  rw [hopfPlumbingMatrix_fin1_apply, abstractOpenBookPosHopfAnnulus_seifertMatrix,
    TauCeti.KnotTheory.trefoilSeifertMatrix_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- `abstractOpenBookFigureEight` realizes the canonical figure-eight Seifert matrix
`TauCeti.KnotTheory.figureEightSeifertMatrix = !![1, 1; 0, -1]`. -/
theorem abstractOpenBookFigureEight_seifertMatrix :
    abstractOpenBookFigureEight.seifertMatrix = TauCeti.KnotTheory.figureEightSeifertMatrix := by
  ext i j
  change hopfPlumbingMatrix abstractOpenBookNegHopfAnnulus.seifertMatrix ![1] .pos i j = _
  rw [hopfPlumbingMatrix_fin1_apply, abstractOpenBookNegHopfAnnulus_seifertMatrix,
    TauCeti.KnotTheory.figureEightSeifertMatrix_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- `abstractOpenBookTrefoil` supports `π₁(S³) ≃* PUnit`. -/
def abstractOpenBookTrefoilPi1Equiv : abstractOpenBookPi1 abstractOpenBookTrefoil ≃* PUnit :=
  (hopfStabilizationDistinctBoundaryPi1Equiv abstractOpenBookPosHopfAnnulus .pos 0 ![1] _
      (AnchoredWord.tail 0 1) _
      (by simpa [abstractOpenBookPosHopfAnnulus] using hopfAnnulus_monodromy_zero .pos)
      _ _).trans
    ((hopfStabilizationSameBoundaryPi1Equiv abstractOpenBookDisk .pos .one
        (fun j ↦ Fin.elim0 j)).trans
      abstractOpenBookDiskPi1Equiv)

/-- `abstractOpenBookFigureEight` supports `π₁(S³) ≃* PUnit`. -/
def abstractOpenBookFigureEightPi1Equiv :
    abstractOpenBookPi1 abstractOpenBookFigureEight ≃* PUnit :=
  (hopfStabilizationDistinctBoundaryPi1Equiv abstractOpenBookNegHopfAnnulus .pos 0 ![1] _
      (AnchoredWord.tail 0 1) _
      (by simpa [abstractOpenBookNegHopfAnnulus] using hopfAnnulus_monodromy_zero .neg)
      _ _).trans
    ((hopfStabilizationSameBoundaryPi1Equiv abstractOpenBookDisk .neg .one
        (fun j ↦ Fin.elim0 j)).trans
      abstractOpenBookDiskPi1Equiv)

/-- The stabilized monodromy of `abstractOpenBookTrefoil` acts nontrivially on the new Hopf core
generator `FreeGroup.of 1`. -/
theorem abstractOpenBookTrefoil_monodromy_last_ne :
    abstractOpenBookTrefoil.monodromy (FreeGroup.of 1) ≠ FreeGroup.of 1 := by
  intro heq
  have h0 := congrFun (congrArg (fun w ↦ Multiplicative.toAdd (freeGroupAb 2 w)) heq) 0
  have hmat := abstractOpenBookTrefoil.monodromy_seifert_compat
    (by
      rw [abstractOpenBookTrefoil_seifertMatrix]
      exact TauCeti.KnotTheory.isUnimodularSeifertMatrix_trefoilSeifertMatrix)
  have h1 : Multiplicative.toAdd
      (freeGroupAb 2 (abstractOpenBookTrefoil.monodromy (FreeGroup.of 1))) 0 =
      (abstractOpenBookTrefoil.seifertMatrixᵀ⁻¹ * abstractOpenBookTrefoil.seifertMatrix) 0 1 := by
    rw [← hmat]; rfl
  have hmul : TauCeti.KnotTheory.trefoilSeifertMatrixᵀ * Matrix.of !![1, -1; 1, 0] =
      TauCeti.KnotTheory.trefoilSeifertMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        TauCeti.KnotTheory.trefoilSeifertMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> decide
  have hVT : IsUnit TauCeti.KnotTheory.trefoilSeifertMatrixᵀ.det := by
    rw [Matrix.det_transpose, TauCeti.KnotTheory.det_trefoilSeifertMatrix]
    exact isUnit_one
  have hprod : TauCeti.KnotTheory.trefoilSeifertMatrixᵀ⁻¹ *
      TauCeti.KnotTheory.trefoilSeifertMatrix = Matrix.of !![1, -1; 1, 0] := by
    conv_lhs => rhs; rw [← hmul]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVT, Matrix.one_mul]
  rw [abstractOpenBookTrefoil_seifertMatrix, hprod] at h1
  rw [h1, freeGroupAb_of] at h0
  exact absurd h0 (by decide)

/-- Knot determinant `|Δ(-1)| = 3` for `abstractOpenBookTrefoil`. -/
theorem abstractOpenBookTrefoil_knotDet :
    abstractOpenBookKnotDet abstractOpenBookTrefoil = 3 := by
  rw [abstractOpenBookKnotDet, abstractOpenBookTrefoil_seifertMatrix]
  exact TauCeti.KnotTheory.knotDeterminant_trefoilSeifertMatrix

/-- Alexander polynomial `T - 1 + T⁻¹` for `abstractOpenBookTrefoil`. -/
theorem abstractOpenBookTrefoil_alexander :
    abstractOpenBookAlexander abstractOpenBookTrefoil =
      LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) := by
  rw [abstractOpenBookAlexander, abstractOpenBookTrefoil_seifertMatrix]
  exact TauCeti.KnotTheory.alexander_trefoilSeifertMatrix

/-- Levine–Tristram signature of `abstractOpenBookTrefoil` on the unit circle. -/
theorem abstractOpenBookTrefoil_tristramLevine (ω : Circle) :
    abstractOpenBookTristramLevine abstractOpenBookTrefoil (ω : ℂ) =
      if 1 / 2 < (ω : ℂ).re then 0 else if (ω : ℂ).re = 1 / 2 then -1 else -2 := by
  rw [abstractOpenBookTristramLevine, abstractOpenBookTrefoil_seifertMatrix]
  exact TauCeti.KnotTheory.tristramLevineSignature_trefoilSeifertMatrix ω

/-- Knot determinant `|Δ(-1)| = 5` for `abstractOpenBookFigureEight`. -/
theorem abstractOpenBookFigureEight_knotDet :
    abstractOpenBookKnotDet abstractOpenBookFigureEight = 5 := by
  rw [abstractOpenBookKnotDet, abstractOpenBookFigureEight_seifertMatrix]
  exact TauCeti.KnotTheory.knotDeterminant_figureEightSeifertMatrix

/-- Alexander polynomial `-T + 3 - T⁻¹` for `abstractOpenBookFigureEight`. -/
theorem abstractOpenBookFigureEight_alexander :
    abstractOpenBookAlexander abstractOpenBookFigureEight =
      -LaurentPolynomial.T 1 + 3 - LaurentPolynomial.T (-1) := by
  rw [abstractOpenBookAlexander, abstractOpenBookFigureEight_seifertMatrix]
  exact TauCeti.KnotTheory.alexander_figureEightSeifertMatrix

/-- Vanishing Levine–Tristram signature of `abstractOpenBookFigureEight` on the unit circle. -/
theorem abstractOpenBookFigureEight_tristramLevine (ω : Circle) :
    abstractOpenBookTristramLevine abstractOpenBookFigureEight (ω : ℂ) = 0 := by
  rw [abstractOpenBookTristramLevine, abstractOpenBookFigureEight_seifertMatrix]
  exact TauCeti.KnotTheory.tristramLevineSignature_figureEightSeifertMatrix_eq_zero ω

/-! ### Summary Stabilization Theorem -/

/-- Summary Hopf-band stabilization theorem for abstract open books:
1. Same-boundary plumbing `(g, k) ↦ (g, k + 1)` preserves `π₁(M)` unconditionally, increments
   `boundaryCount` by `1`, decrements `eulerChar` by `1`, and in the boundary-parallel case
   (`a = 0`) shifts the Seifert determinant by `s.selfLinking`, doubles `knotDet`, and shifts
   `σ_{-1}` by `s.selfLinking`.
2. Distinct-boundary plumbing `(g, k + 1) ↦ (g + 1, k)` preserves `π₁(M)` (for invariant transverse
   `w₀`), decrements `boundaryCount` by `1`, decrements `eulerChar` by `1`, and produces genuinely
   distinct positive and negative stabilized monodromies. -/
theorem abstractOpenBook_hopfStabilization :
    (∀ {g k : ℕ} (OB : AbstractOpenBook g k) (s : HopfStabilizationSign)
        (w₀ : AnchoredWord (2 * g + k))
        (h_disj : ∀ j : Fin k,
          dehnTwistShear s
              (TauCeti.KnotTheory.seifertIntersection OB.seifertMatrix *ᵥ
                Multiplicative.toAdd (freeGroupAb (2 * g + k) w₀.toWord))
              w₀ 0 (FreeGroup.map Fin.castSucc (OB.boundaryLoops j)) =
            FreeGroup.map Fin.castSucc (OB.boundaryLoops j)),
      let OB' := hopfStabilizationSameBoundary OB s w₀ h_disj
      Nonempty (abstractOpenBookPi1 OB' ≃* abstractOpenBookPi1 OB) ∧
        OB'.boundaryCount = OB.boundaryCount + 1 ∧
        OB'.eulerChar = OB.eulerChar - 1 ∧
        abstractOpenBookSeifertDet OB' = abstractOpenBookSeifertDet OB * s.selfLinking) ∧
    (∀ {g k : ℕ} (OB : AbstractOpenBook g k) (s : HopfStabilizationSign),
      let OB₀ := hopfStabilizationSameBoundaryZero OB s
      abstractOpenBookKnotDet OB₀ = 2 * abstractOpenBookKnotDet OB ∧
        abstractOpenBookTristramLevine OB₀ (-1) =
          abstractOpenBookTristramLevine OB (-1) + s.selfLinking) ∧
    (∀ {g k : ℕ} (OB : AbstractOpenBook g (k + 1)) (j₀ : Fin (k + 1))
        (a : Fin (2 * g + (k + 1)) → ℤ)
        (ha_pair :
          Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) (OB.boundaryLoops j₀)) ⬝ᵥ a = 1)
        (w₀ : AnchoredWord (2 * g + (k + 1)))
        (haw₀ : a ⬝ᵥ Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) w₀.toWord) = 1),
        OB.monodromy w₀.toWord = w₀.toWord →
        ∀ (hτ_compat : TauCeti.KnotTheory.IsUnimodularSeifertMatrix OB.seifertMatrix →
          Multiplicative.toAdd (freeGroupAb (2 * g + (k + 1)) (OB.boundaryTwists j₀)) =
            OB.seifertMatrixᵀ⁻¹ *ᵥ a)
        (h_disj_pos : ∀ j : Fin k,
          dehnTwistShear .pos a w₀ 1
              (FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) =
            FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j)))
        (h_disj_neg : ∀ j : Fin k,
          dehnTwistShear .neg a w₀ 1
              (FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))) =
            FreeGroup.map Fin.castSucc (OB.boundaryLoops (j₀.succAbove j))),
      let OB_pos :=
        hopfStabilizationDistinctBoundary OB .pos j₀ a ha_pair w₀ haw₀ hτ_compat h_disj_pos
      let OB_neg :=
        hopfStabilizationDistinctBoundary OB .neg j₀ a ha_pair w₀ haw₀ hτ_compat h_disj_neg
      Nonempty (abstractOpenBookPi1 OB_pos ≃* abstractOpenBookPi1 OB) ∧
        Nonempty (abstractOpenBookPi1 OB_neg ≃* abstractOpenBookPi1 OB) ∧
        OB_pos.boundaryCount + 1 = OB.boundaryCount ∧
        OB_pos.eulerChar = OB.eulerChar - 1 ∧
        OB_pos.monodromy ≠ OB_neg.monodromy) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g k OB s w₀ h_disj
    refine ⟨⟨hopfStabilizationSameBoundaryPi1Equiv OB s w₀ h_disj⟩, rfl,
      by simp only [AbstractOpenBook.eulerChar_def]; push_cast; ring,
      hopfStabilizationSameBoundary_seifertDet OB s w₀ h_disj⟩
  · intro g k OB s
    exact ⟨hopfStabilizationSameBoundaryZero_knotDet OB s,
      hopfStabilizationSameBoundaryZero_tristramLevine_neg_one OB s⟩
  · intro g k OB j₀ a ha_pair w₀ haw₀ hw₀_fix hτ_compat h_disj_pos h_disj_neg
    refine ⟨⟨hopfStabilizationDistinctBoundaryPi1Equiv OB .pos j₀ a ha_pair w₀ haw₀ hw₀_fix
        hτ_compat h_disj_pos⟩,
      ⟨hopfStabilizationDistinctBoundaryPi1Equiv OB .neg j₀ a ha_pair w₀ haw₀ hw₀_fix
        hτ_compat h_disj_neg⟩,
      rfl, by simp only [AbstractOpenBook.eulerChar_def]; push_cast; ring,
      hopfStabilizationDistinctBoundary_monodromy_pos_ne_neg OB j₀ a ha_pair w₀ haw₀ hτ_compat
        h_disj_pos h_disj_neg⟩

end

end PaperLib.LowDimTopology.Contact
