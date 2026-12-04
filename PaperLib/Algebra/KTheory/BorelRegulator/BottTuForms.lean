/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth
public import PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
public import PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover

import all PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.SmoothSingular.Stokes

/-!
# Bott–Tu Recursive Poincaré Forms and Radial-Vanishing Stokes Identification

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) the recursive
equivariant Bott–Tu Poincaré forms `btForm` on the Voronoi Čech–de Rham bicomplex over
`ArchPosCone F₀ N`:

1. **Bott–Tu Recursion (`btForm`, `btForm_spec`)**: defines the form-valued Čech coboundary
   `cechDiffForm`, the single Poincaré step `btStep`, and the degree-`(p, d)` forms `btForm`,
   proving `C^1` regularity, the zig-zag exterior derivative law, `congElem F₀ N`-equivariance,
   and logarithmic Cartan-gauge bounds `C * (cartanGauge P) ^ (p + 1)`.
2. **Radial Vanishing Lemma (`integral_coneSimplex_poincareHomotopy_eq_zero`)**: proves pointwise
   vanishing of the pullback of `poincareHomotopy (P k₀).1 η` on every affine cone simplex
   containing its center vertex `P k₀`.
3. **Telescoping Stokes Identification (`cechDiffForm_btForm_top_const`,
   `btConst_eq_signed_cochain`)**: proves that the top Čech coboundary
   `cechDiffForm (btForm ... m 0)` is constant and equals `(-1)^{(m+1)(m+2)/2}` times the
   pulled-back homogeneous simplicial cochain of `invSmoothForm φ`.
-/

public noncomputable section

open AffineMap Bundle CategoryTheory Filter Function Matrix MeasureTheory Metric Module
open NumberField Opposite Set Simplicial Submodule TopologicalSpace Topology
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCuspForms
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open TauCeti
open scoped BigOperators Manifold Matrix MatrixGroups Matrix.Norms.L2Operator NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.BorelRegulator.BottTuForms

attribute [local instance] Matrix.l2OpNormedAlgebraReal

section BottTuPrimitive

/-- Index reindexing of a continuous alternating map along an equivalence `ι₁ ≃ ι₂`
(`\label{def:br-btf-bt}`). -/
@[expose]
def altDomCongr {E F ι₁ ι₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : ι₁ ≃ ι₂)
    (f : E [⋀^ι₁]→L[ℝ] F) : E [⋀^ι₂]→L[ℝ] F :=
  { toContinuousMultilinearMap := f.toContinuousMultilinearMap.domDomCongr e
    map_eq_zero_of_eq' := fun v i j hij hne ↦ by
      exact f.map_eq_zero_of_eq (v ∘ e) (i := e.symm i) (j := e.symm j)
        (by simpa using hij) (e.symm.injective.ne hne) }

/-- Pointwise evaluation of `altDomCongr` (`\label{def:br-btf-bt}`). -/
@[simp]
theorem altDomCongr_apply {E F ι₁ ι₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : ι₁ ≃ ι₂)
    (f : E [⋀^ι₁]→L[ℝ] F) (v : ι₂ → E) :
    altDomCongr e f v = f (v ∘ e) := rfl

@[simp]
theorem altDomCongr_refl {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E [⋀^ι]→L[ℝ] F) :
    altDomCongr (Equiv.refl ι) f = f := by
  ext v; rfl

/-- Linear isometry equivalence version of `altDomCongr` (`\label{def:br-btf-bt}`). -/
@[expose]
def altDomCongrLIE {E F ι₁ ι₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) : (E [⋀^ι₁]→L[ℝ] F) ≃ₗᵢ[ℝ] (E [⋀^ι₂]→L[ℝ] F) :=
  { toFun := altDomCongr e
    invFun := altDomCongr e.symm
    left_inv := fun f ↦ by ext v; simp [altDomCongr_apply, Function.comp_def]
    right_inv := fun f ↦ by ext v; simp [altDomCongr_apply, Function.comp_def]
    map_add' := fun _ _ ↦ by ext v; rfl
    map_smul' := fun _ _ ↦ by ext v; rfl
    norm_map' := fun f ↦ by
      have h1 : ‖altDomCongr e f‖ ≤ ‖f‖ :=
        ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
          rw [altDomCongr_apply]
          exact (f.le_opNorm (v ∘ e)).trans_eq (by
            congr 1; exact Fintype.prod_equiv e (fun i ↦ ‖v (e i)‖) (fun j ↦ ‖v j‖) fun _ ↦ rfl)
      have h2 : ‖f‖ ≤ ‖altDomCongr e f‖ :=
        ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
          have hv : f v = altDomCongr e f (v ∘ e.symm) := by
            rw [altDomCongr_apply]; congr 1; funext i; simp
          rw [hv]
          exact ((altDomCongr e f).le_opNorm (v ∘ e.symm)).trans_eq (by
            congr 1; exact Fintype.prod_equiv e.symm (fun i ↦ ‖v (e.symm i)‖) (fun j ↦ ‖v j‖)
              fun _ ↦ rfl)
      exact le_antisymm h1 h2 }

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Bott–Tu telescoping sign `btSign 0 = 1`, `btSign (p + 1) = (-1)^p * btSign p`
(`\label{def:br-btf-bt}`). -/
@[expose]
def btSign (p : ℕ) : ℝ :=
  match p with
  | 0 => 1
  | p + 1 => (-1 : ℝ) ^ p * btSign p

theorem btSign_cancel (p : ℕ) :
    btSign p + (-1 : ℝ) ^ (p + 1) * btSign (p + 1) = 0 := by
  simp only [btSign]
  have h : (-1 : ℝ) ^ (p + 1) * ((-1 : ℝ) ^ p * btSign p) = (-1 : ℝ) ^ (2 * p + 1) * btSign p := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; ring

theorem btSign_mul_triSign (m : ℕ) :
    btSign m * (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) = -1 := by
  induction m with
  | zero => norm_num [btSign]
  | succ m ih =>
      simp only [btSign]
      have htri : (m + 1 + 1) * (m + 1 + 2) / 2 = (m + 1) * (m + 2) / 2 + (m + 2) := by
        have h1 : (m + 1 + 1) * (m + 1 + 2) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by omega)]
      rw [htri, pow_add]
      have h2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 2) = 1 := by
        rw [← pow_add, show m + (m + 2) = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℝ) ^ m * btSign m * ((-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) * (-1 : ℝ) ^ (m + 2))
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 2)) *
              (btSign m * (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2)) := by ring
        _ = -1 := by rw [h2, ih, one_mul]

/-- Čech coboundary of a form-valued cochain on `VoronoiFace F₀ N` (`\label{def:br-btf-bt}`). -/
@[expose]
def cechDiffForm {p d : ℕ}
    (β : (Fin (p + 1) → VoronoiFace F₀ N) →
      ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (S : Fin (p + 2) → VoronoiFace F₀ N) (x : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ :=
  ∑ j : Fin (p + 2), (-1 : ℝ) ^ (j : ℕ) • β (S ∘ j.succAbove) x

/-- Single Bott–Tu Poincaré homotopy step centered at the last vertex `S (Fin.last (p + 1))`
(`\label{def:br-btf-bt}`). -/
@[expose]
def btStep {p d : ℕ}
    (β : (Fin (p + 1) → VoronoiFace F₀ N) →
      ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ)
    (S : Fin (p + 2) → VoronoiFace F₀ N) :
    ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ :=
  poincareHomotopy (faceOrbitBasepoint (S (Fin.last (p + 1)))).1 (cechDiffForm β S)

/-- Recursive Bott–Tu forms `btForm ω₀ p d hpd S` (`p + d = m`) (`\label{def:br-btf-bt}`). -/
@[expose]
def btForm {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (p d : ℕ) (h : p + d = m)
    (S : Fin (p + 1) → VoronoiFace F₀ N) :
    ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ :=
  match p with
  | 0 => by
      have hd : d = m := by omega
      subst hd
      exact poincareHomotopy (faceOrbitBasepoint (S 0)).1 ω₀
  | p + 1 =>
      btStep (btForm ω₀ p (d + 1) (by omega)) S

theorem cechDiffForm_cechDiffForm {p d : ℕ}
    (β : (Fin (p + 1) → VoronoiFace F₀ N) →
      ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (T : Fin (p + 3) → VoronoiFace F₀ N) (x : ArchHermSpace F₀ N) :
    cechDiffForm (cechDiffForm β) T x = 0 := by
  ext v
  simp only [cechDiffForm, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, Function.comp_assoc]
  have hsign : ∀ (i : Fin (p + 3)) (j : Fin (p + 2)),
      (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (j : ℕ) * β (T ∘ i.succAbove ∘ j.succAbove) x v) =
        (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * β (T ∘ i.succAbove ∘ j.succAbove) x v := by
    intro i j; rw [pow_add]; ring
  simp_rw [hsign]
  have hsplit : ∑ i : Fin (p + 3), ∑ j : Fin (p + 2),
        (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * β (T ∘ i.succAbove ∘ j.succAbove) x v =
      (∑ q ∈ Finset.univ.filter (fun q : Fin (p + 3) × Fin (p + 2) ↦ (q.1 : ℕ) ≤ q.2),
        (-1 : ℝ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) * β (T ∘ q.1.succAbove ∘ q.2.succAbove) x v) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin (p + 3) × Fin (p + 2) ↦ (q.2 : ℕ) < q.1),
        (-1 : ℝ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) * β (T ∘ q.1.succAbove ∘ q.2.succAbove) x v) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin (p + 3) × Fin (p + 2) ↦ (q.1 : ℕ) ≤ q.2) _).symm.trans ?_
    congr 1; exact Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
  rw [hsplit]
  have hneg : ∑ q ∈ Finset.univ.filter (fun q : Fin (p + 3) × Fin (p + 2) ↦ (q.1 : ℕ) ≤ q.2),
        (-1 : ℝ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) * β (T ∘ q.1.succAbove ∘ q.2.succAbove) x v =
      - ∑ q ∈ Finset.univ.filter (fun q : Fin (p + 3) × Fin (p + 2) ↦ (q.2 : ℕ) < q.1),
        (-1 : ℝ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) * β (T ∘ q.1.succAbove ∘ q.2.succAbove) x v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun q hq ↦ (q.2.succ, q.1.castPred (show q.1 ≠ Fin.last (p + 2)
        from fun h0 ↦ by
          have hle := (Finset.mem_filter.mp hq).2
          have h1 := congrArg Fin.val h0
          simp only [Fin.val_last] at h1; omega)))
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hle := (Finset.mem_filter.mp hq).2; change (q.1 : ℕ) < (q.2 : ℕ) + 1; omega⟩)
      (fun q₁ _ q₂ _ heq ↦ Prod.ext (Fin.ext (congrArg (fun r ↦ (r.2 : ℕ)) heq))
        (Fin.succ_injective _ (congrArg Prod.fst heq)))
      (fun r hr ↦ by
        have hlt := (Finset.mem_filter.mp hr).2
        have hr1 : r.1 ≠ 0 := fun h0 ↦ by simp [h0] at hlt
        exact ⟨(r.2.castSucc, r.1.pred hr1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [Fin.val_castSucc, Fin.val_pred]; omega⟩,
          Prod.ext (Fin.succ_pred _ hr1) (Fin.ext rfl)⟩)
      fun q hq ↦ by
        have hle := (Finset.mem_filter.mp hq).2
        have hne : q.1 ≠ Fin.last (p + 2) := fun h0 ↦ by
          have h1 := congrArg Fin.val h0; simp only [Fin.val_last] at h1; omega
        have hval : ∀ {n : ℕ} (i : Fin (n + 1)) (j : Fin n),
            (i.succAbove j : ℕ) = if (j : ℕ) < (i : ℕ) then (j : ℕ) else (j : ℕ) + 1 :=
          fun i j ↦ by
            by_cases h : j.castSucc < i
            · rw [Fin.succAbove_of_castSucc_lt _ _ h,
                ite_eq_left (by simpa [Fin.lt_def] using h)]; rfl
            · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h),
                ite_eq_right (by simpa [Fin.lt_def] using h)]; rfl
        have hcomp_s : q.1.succAbove ∘ q.2.succAbove =
            q.2.succ.succAbove ∘ (q.1.castPred hne).succAbove := by
          funext k; apply Fin.ext
          simp only [Function.comp_apply, hval, Fin.val_succ]
          change (if (if (k : ℕ) < (q.2 : ℕ) then (k : ℕ) else (k : ℕ) + 1) < (q.1 : ℕ)
              then (if (k : ℕ) < (q.2 : ℕ) then (k : ℕ) else (k : ℕ) + 1)
              else (if (k : ℕ) < (q.2 : ℕ) then (k : ℕ) else (k : ℕ) + 1) + 1) =
            (if (if (k : ℕ) < (q.1 : ℕ) then (k : ℕ) else (k : ℕ) + 1) < (q.2 : ℕ) + 1
              then (if (k : ℕ) < (q.1 : ℕ) then (k : ℕ) else (k : ℕ) + 1)
              else (if (k : ℕ) < (q.1 : ℕ) then (k : ℕ) else (k : ℕ) + 1) + 1)
          split_ifs <;> omega
        rw [hcomp_s]
        change (-1 : ℝ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) * _ =
          -((-1 : ℝ) ^ (((q.2 : ℕ) + 1) + (q.1 : ℕ)) * _)
        have hexp : (q.2 : ℕ) + 1 + (q.1 : ℕ) = ((q.1 : ℕ) + (q.2 : ℕ)) + 1 := by omega
        rw [hexp, pow_succ]; ring
  rw [hneg, neg_add_cancel]; rfl

theorem extDeriv_cechDiffForm {p d : ℕ}
    {β : (Fin (p + 1) → VoronoiFace F₀ N) →
      ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hβ : ∀ S, ContDiffOn ℝ 1 (β S) (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (S : Fin (p + 2) → VoronoiFace F₀ N) {x : ArchHermSpace F₀ N}
    (hx : x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    extDeriv (cechDiffForm β S) x =
      cechDiffForm (fun T y ↦ extDeriv (β T) y) S x := by
  have hdiff : ∀ j : Fin (p + 2),
      DifferentiableAt ℝ (fun y ↦ (-1 : ℝ) ^ (j : ℕ) • β (S ∘ j.succAbove) y) x := fun j ↦
    (differentiableAt_const ((-1 : ℝ) ^ (j : ℕ))).smul
      (((hβ (S ∘ j.succAbove)).contDiffAt
        ((archPosConeOpens F₀ N).isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
  have hsum_fd : HasFDerivAt (cechDiffForm β S)
      (∑ j : Fin (p + 2), fderiv ℝ (fun y ↦ (-1 : ℝ) ^ (j : ℕ) • β (S ∘ j.succAbove) y) x) x :=
    HasFDerivAt.fun_sum fun j _ ↦ (hdiff j).hasFDerivAt
  rw [extDeriv, hsum_fd.fderiv]
  change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ArchHermSpace F₀ N) ℝ
      (∑ j : Fin (p + 2), fderiv ℝ (fun y ↦ (-1 : ℝ) ^ (j : ℕ) • β (S ∘ j.succAbove) y) x) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change extDeriv (fun y ↦ (-1 : ℝ) ^ (j : ℕ) • β (S ∘ j.succAbove) y) x = _
  exact extDeriv_fun_smul ((-1 : ℝ) ^ (j : ℕ)) (β (S ∘ j.succAbove))

/-- Joint properties of `btForm (invSmoothFormAmb φ)`: $C^1$ regularity, exact exterior derivative,
`congElem F₀ N`-equivariance, and logarithmic Cartan gauge bound (`\label{prop:br-btd-forms}`). -/
theorem btForm_spec (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1)) :
    ∀ (p d : ℕ) (h : p + d = m),
      (∀ S, ContDiffOn ℝ 1 (btForm (invSmoothFormAmb φ) p d h S)
        (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) ∧
      (∀ S x, x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        extDeriv (btForm (invSmoothFormAmb φ) p d h S) x =
          match p, h with
          | 0, h0 => altDomCongr (finCongr (by omega)) (invSmoothFormAmb φ x)
          | p' + 1, h1 => cechDiffForm (btForm (invSmoothFormAmb φ) p' (d + 1) (by omega)) S x) ∧
      (∀ (γ : congElem F₀ N) S x, x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (btForm (invSmoothFormAmb φ) p d h (fun i ↦ congProdIncl F₀ N γ • S i)
            (archHermAct (archEmbed F₀ N γ.1.1) x)).compContinuousLinearMap
              (archHermAct (archEmbed F₀ N γ.1.1)) =
          btForm (invSmoothFormAmb φ) p d h S x) ∧
      (∀ S, ∃ C > 0, ∀ P : ArchPosCone F₀ N,
        cartanFormNorm (btForm (invSmoothFormAmb φ) p d h S) P ≤
          C * (cartanGauge P) ^ (p + 1)) := by
  intro p
  induction p with
  | zero =>
      intro d h
      have hd : d = m := by omega
      subst hd
      have hconv := convex_archPosConeOpens F₀ N
      have hopen := (archPosConeOpens F₀ N).isOpen
      have hω_cd := contDiffOn_invSmoothFormAmb φ
      have hω_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
          extDeriv (invSmoothFormAmb φ) y = 0 := fun _ hy ↦ extDeriv_invSmoothFormAmb_eq_zero φ hy
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := cartanFormNorm_invSmoothForm_le φ
      refine ⟨fun S ↦ ?_, fun S x hx ↦ ?_, fun γ S x hx ↦ ?_, fun S ↦ ?_⟩
      · exact (hconv.starConvex (faceOrbitBasepoint (S 0)).2).contDiffOn_poincareHomotopy
          hopen hω_cd
      · have h1 := (hconv.starConvex (faceOrbitBasepoint (S 0)).2).extDeriv_poincareHomotopy
          hopen hω_cd hω_cl hx
        ext v
        exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ ↦ α v) h1
      · let g := archEmbed F₀ N γ.1.1
        have hseg : segment ℝ (archHermAct g (faceOrbitBasepoint (S 0)).1) (archHermAct g x) ⊆
            (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
          hconv.segment_subset (archConeAct g (faceOrbitBasepoint (S 0))).2
            (archConeAct g ⟨x, hx⟩).2
        have hpull := poincareHomotopy_pullback_apply (archHermAct g)
          (y₀ := (faceOrbitBasepoint (S 0)).1) (x := x) (hω_cd.continuousOn.mono hseg)
        have hbp : archHermAct g (faceOrbitBasepoint (S 0)).1 =
            (faceOrbitBasepoint (congProdIncl F₀ N γ • S 0)).1 :=
          congrArg Subtype.val (faceOrbitBasepoint_smul hN γ (S 0))
        have hinv : EqOn (fun y ↦ (invSmoothFormAmb φ (archHermAct g y)).compContinuousLinearMap
              (archHermAct g)) (invSmoothFormAmb φ) (segment ℝ (faceOrbitBasepoint (S 0)).1 x) :=
          fun y hy ↦ by
            have hy_mem := hconv.segment_subset (faceOrbitBasepoint (S 0)).2 hx hy
            ext v
            let yP : ArchPosCone F₀ N := ⟨y, hy_mem⟩
            let v' : Fin (d + 1) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) yP := v
            have hmp := congrArg
              (fun η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (d + 1) ↦
                η.1 yP v') (mpullback_archConeAct_invSmoothForm g φ)
            have hmf : ∀ i, mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
                (archConeAct g) yP (v' i) = archHermAct g (v i) := fun i ↦
              mfderiv_openSubmanifold_apply (f := archConeAct g) (fun _ ↦ rfl)
                (archHermAct g).hasFDerivAt (v' i)
            rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply] at hmp
            simp only [hmf, invSmoothFormAmb_eq] at hmp
            exact hmp
        change (poincareHomotopy (faceOrbitBasepoint (congProdIncl F₀ N γ • S 0)).1
            (invSmoothFormAmb φ) (archHermAct g x)).compContinuousLinearMap (archHermAct g) =
          poincareHomotopy (faceOrbitBasepoint (S 0)).1 (invSmoothFormAmb φ) x
        rw [← hbp, ← hpull, poincareHomotopy_congr hinv]
      · exact cartanFormNorm_poincareHomotopy_le (faceOrbitBasepoint (S 0)) hω_cd.continuousOn
          hC₀_pos.le hC₀
  | succ p ih =>
      intro d h
      obtain ⟨hcd_prev, hd_prev, heq_prev, hbd_prev⟩ := ih (d + 1) (by omega)
      have hconv := convex_archPosConeOpens F₀ N
      have hopen := (archPosConeOpens F₀ N).isOpen
      have hdiff_cd : ∀ S : Fin (p + 2) → VoronoiFace F₀ N,
          ContDiffOn ℝ 1 (cechDiffForm (btForm (invSmoothFormAmb φ) p (d + 1) (by omega)) S)
            (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := fun S ↦
        ContDiffOn.sum fun j _ ↦
          (contDiffOn_const (c := (-1 : ℝ) ^ (j : ℕ))).smul (hcd_prev (S ∘ j.succAbove))
      have hdiff_cl : ∀ (S : Fin (p + 2) → VoronoiFace F₀ N) (x : ArchHermSpace F₀ N),
          x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
          extDeriv (cechDiffForm (btForm (invSmoothFormAmb φ) p (d + 1) (by omega)) S) x = 0 :=
        fun S x hx ↦ by
          rw [extDeriv_cechDiffForm hcd_prev S hx]
          cases p with
          | zero =>
              have h1 : ∀ j : Fin 2, extDeriv (btForm (invSmoothFormAmb φ) 0 (d + 1) (by omega)
                  (S ∘ j.succAbove)) x =
                  altDomCongr (finCongr (by omega)) (invSmoothFormAmb φ x) :=
                fun j ↦ hd_prev (S ∘ j.succAbove) x hx
              unfold cechDiffForm
              simp_rw [h1]
              rw [Fin.sum_univ_two]; simp
          | succ p' =>
              have h1 : ∀ j : Fin (p' + 3),
                  extDeriv (btForm (invSmoothFormAmb φ) (p' + 1) (d + 1) (by omega)
                    (S ∘ j.succAbove)) x =
                  cechDiffForm (btForm (invSmoothFormAmb φ) p' (d + 2) (by omega))
                    (S ∘ j.succAbove) x := fun j ↦ hd_prev (S ∘ j.succAbove) x hx
              unfold cechDiffForm
              simp_rw [h1]
              exact cechDiffForm_cechDiffForm _ S x
      refine ⟨fun S ↦ ?_, fun S x hx ↦ ?_, fun γ S x hx ↦ ?_, fun S ↦ ?_⟩
      · exact (hconv.starConvex
            (faceOrbitBasepoint (S (Fin.last (p + 1)))).2).contDiffOn_poincareHomotopy
          hopen (hdiff_cd S)
      · exact (hconv.starConvex
            (faceOrbitBasepoint (S (Fin.last (p + 1)))).2).extDeriv_poincareHomotopy
          hopen (hdiff_cd S) (hdiff_cl S) hx
      · let g := archEmbed F₀ N γ.1.1
        have hbp : archHermAct g (faceOrbitBasepoint (S (Fin.last (p + 1)))).1 =
            (faceOrbitBasepoint (congProdIncl F₀ N γ • S (Fin.last (p + 1)))).1 :=
          congrArg Subtype.val (faceOrbitBasepoint_smul hN γ (S (Fin.last (p + 1))))
        have hseg : segment ℝ (archHermAct g (faceOrbitBasepoint (S (Fin.last (p + 1)))).1)
            (archHermAct g x) ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
          hconv.segment_subset (archConeAct g (faceOrbitBasepoint (S (Fin.last (p + 1))))).2
            (archConeAct g ⟨x, hx⟩).2
        have hpull := poincareHomotopy_pullback_apply (archHermAct g)
          (y₀ := (faceOrbitBasepoint (S (Fin.last (p + 1)))).1) (x := x)
          ((hdiff_cd (fun i ↦ congProdIncl F₀ N γ • S i)).continuousOn.mono hseg)
        have hinv : EqOn (fun y ↦
            (cechDiffForm (btForm (invSmoothFormAmb φ) p (d + 1) (by omega))
              (fun i ↦ congProdIncl F₀ N γ • S i) (archHermAct g y)).compContinuousLinearMap
                (archHermAct g))
            (cechDiffForm (btForm (invSmoothFormAmb φ) p (d + 1) (by omega)) S)
            (segment ℝ (faceOrbitBasepoint (S (Fin.last (p + 1)))).1 x) := fun y hy ↦ by
          have hy_mem := hconv.segment_subset (faceOrbitBasepoint (S (Fin.last (p + 1)))).2 hx hy
          unfold cechDiffForm
          dsimp only
          rw [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
          congr 1
          exact heq_prev γ (S ∘ j.succAbove) y hy_mem
        change (poincareHomotopy (faceOrbitBasepoint (congProdIncl F₀ N γ • S (Fin.last (p + 1)))).1
            (cechDiffForm (btForm (invSmoothFormAmb φ) p (d + 1) (by omega))
              (fun i ↦ congProdIncl F₀ N γ • S i)) (archHermAct g x)).compContinuousLinearMap
            (archHermAct g) =
          poincareHomotopy (faceOrbitBasepoint (S (Fin.last (p + 1)))).1
            (cechDiffForm (btForm (invSmoothFormAmb φ) p (d + 1) (by omega)) S) x
        rw [← hbp, ← hpull, poincareHomotopy_congr hinv]
      · choose Cj hCj_pos hCj using fun j : Fin (p + 2) ↦ hbd_prev (S ∘ j.succAbove)
        have hsum_bd : ∀ P : ArchPosCone F₀ N,
            cartanFormNorm (cechDiffForm (btForm (invSmoothFormAmb φ) p (d + 1) (by omega)) S) P ≤
              (∑ j : Fin (p + 2), Cj j) * (cartanGauge P) ^ (p + 1) := fun P ↦ by
          change ‖(∑ j : Fin (p + 2), (-1 : ℝ) ^ (j : ℕ) •
              btForm (invSmoothFormAmb φ) p (d + 1) (by omega) (S ∘ j.succAbove) P.1
              ).compContinuousLinearMap (posSqrtConjCLM P)‖ ≤ _
          rw [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, norm_smul,
            Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hCj j P
        exact cartanFormNorm_poincareHomotopy_le (faceOrbitBasepoint (S (Fin.last (p + 1))))
          (hdiff_cd S).continuousOn (Finset.sum_nonneg fun j _ ↦ (hCj_pos j).le) hsum_bd

/-- **Radial Vanishing Lemma**: the integral of `poincareHomotopy (P k₀).1 η` over any affine cone
simplex `coneSimplex P` containing its center vertex `P k₀` vanishes identically
(`\label{lem:br-btf-radial}`). -/
theorem integral_coneSimplex_poincareHomotopy_eq_zero {d : ℕ}
    (P : Fin (d + 1) → ArchPosCone F₀ N) (k₀ : Fin (d + 1))
    (η : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ) :
    (coneSimplex P).integral
      (fun Q : ArchPosCone F₀ N ↦ poincareHomotopy (P k₀).1 η Q.1) = 0 := by
  cases d with
  | zero =>
      have hk0 : k₀ = 0 := Fin.eq_zero k₀
      subst hk0
      let ω₀ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 0 :=
        fun Q ↦ poincareHomotopy (P 0).1 η Q.1
      change (coneSimplex P).integral ω₀ = 0
      rw [RoughForm.eq_ofFunction ω₀, SmoothSimplex.integral_ofFunction]
      have h0 : (coneSimplex P).toContinuousMap ⟨0, zero_mem_fullSimplex 0⟩ = P 0 := by
        apply Subtype.ext; rw [coe_coneSimplex_apply]; simp
      rw [h0]
      change poincareHomotopy (P 0).1 η (P 0).1 0 = 0
      rw [poincareHomotopy_self]; rfl
  | succ d =>
      let g : EuclideanSpace ℝ (Fin (d + 1)) → ArchPosCone F₀ N := (coneSimplex P).extension
      let ω : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (d + 1) :=
        fun Q ↦ poincareHomotopy (P k₀).1 η Q.1
      change (coneSimplex P).integral ω = 0
      rw [SmoothSimplex.integral_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx_eq : (g x : ArchHermSpace F₀ N) = coneSimplexAmbient P x := by
        have h := congrArg Subtype.val ((coneSimplex P).extension_coe ⟨x, hx⟩)
        exact h.trans ((coe_coneSimplex_apply P ⟨x, hx⟩).trans
          (coneSimplexAmbient_eq_barycentric P ⟨x, hx⟩).symm)
      -- Derivative of `coneSimplexAmbient P` along `e_i` is `(P i.succ).1 - (P 0).1`
      let v : Fin (d + 1) → ArchHermSpace F₀ N := fun i ↦ (P i.succ).1 - (P 0).1
      have hsub_eq : coneSimplexAmbient P x - (P 0).1 = ∑ i : Fin (d + 1), x i • v i := by
        unfold coneSimplexAmbient
        simp only [v, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.sum_smul]
        abel
      let c : Fin (d + 1) → ℝ := fun i ↦ x i - if i.succ = k₀ then 1 else 0
      have hrad : coneSimplexAmbient P x - (P k₀).1 = ∑ i : Fin (d + 1), c i • v i := by
        rcases Fin.eq_zero_or_eq_succ k₀ with rfl | ⟨j₀, rfl⟩
        · have hc : ∀ i : Fin (d + 1), c i = x i := fun i ↦ by
            simp only [c, Fin.succ_ne_zero, ↓reduceIte, sub_zero]
          simpa only [hc] using hsub_eq
        · have hc : ∑ i : Fin (d + 1), c i • v i = (∑ i : Fin (d + 1), x i • v i) - v j₀ := by
            have h1 : ∀ i : Fin (d + 1), c i • v i =
                x i • v i - (if i = j₀ then v j₀ else 0) := fun i ↦ by
              dsimp only [c]
              by_cases hij : i = j₀
              · subst hij; simp [sub_smul]
              · have hne : i.succ ≠ j₀.succ := fun h ↦ hij (Fin.succ_injective _ h)
                simp [hij, hne]
            simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hc, ← hsub_eq]; dsimp only [v]; abel
      -- Compute `mfderivWithin g (fullSimplex (d+1)) x (e_i) = v i`
      let Llin : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ArchHermSpace F₀ N :=
        { toFun := fun u ↦ ∑ i : Fin (d + 1), u i • v i
          map_add' := fun u₁ u₂ ↦ by
            simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r u ↦ by
            simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_smul,
              Finset.smul_sum] }
      have hfd_amb : HasFDerivAt (coneSimplexAmbient P) Llin.toContinuousLinearMap x := by
        have heq : coneSimplexAmbient P = fun u ↦ (P 0).1 + Llin.toContinuousLinearMap u := by
          funext u
          change (1 - ∑ i : Fin (d + 1), u i) • (P 0).1 + ∑ i : Fin (d + 1), u i • (P i.succ).1 =
            (P 0).1 + ∑ i : Fin (d + 1), u i • ((P i.succ).1 - (P 0).1)
          simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.sum_smul]
          abel
        rw [heq]
        exact Llin.toContinuousLinearMap.hasFDerivAt.const_add (P 0).1
      have hmf_vec : ∀ i : Fin (d + 1),
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ArchHermSpace F₀ N)
            g (fullSimplex (d + 1)) x (EuclideanSpace.single i 1) : ArchHermSpace F₀ N) = v i := by
        intro i
        have hcomp_g : EqOn g (coneSimplexMap P) (fullSimplex (d + 1)) := fun y hy ↦ by
          apply Subtype.ext
          have h1 := (congrArg Subtype.val ((coneSimplex P).extension_coe ⟨y, hy⟩)).trans
            ((coe_coneSimplex_apply P ⟨y, hy⟩).trans
              (coneSimplexAmbient_eq_barycentric P ⟨y, hy⟩).symm)
          have hy' : coneSimplexAmbient P y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
            coneSimplexAmbient_mem P hy
          exact h1.trans (by simp only [coneSimplexMap, hy', ↓reduceDIte])
        have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
            𝓘(ℝ, ArchHermSpace F₀ N) (coneSimplexMap P) x :=
          ((contMDiffOn_coneSimplexMap P).contMDiffAt
            (mem_nhdsSet_iff_forall.mp (coneSimplex_nhds P) x hx)).mdifferentiableAt (by simp)
        have hmf_eq : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ArchHermSpace F₀ N)
            g (fullSimplex (d + 1)) x =
            mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ArchHermSpace F₀ N)
              (coneSimplexMap P) x := by
          rw [mfderivWithin_congr hcomp_g (hcomp_g hx),
            mfderivWithin_eq_mfderiv ((uniqueDiffOn_fullSimplex (d + 1)).uniqueMDiffOn x hx) hmd]
          ext u; rfl
        let ei : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) x := EuclideanSpace.single i 1
        have hsub : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ArchHermSpace F₀ N)
            (Subtype.val ∘ coneSimplexMap P) x ei : ArchHermSpace F₀ N) =
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ArchHermSpace F₀ N)
              (coneSimplexMap P) x ei : ArchHermSpace F₀ N) :=
          Manifold.mfderiv_subtype_val_comp_apply
            (I := 𝓘(ℝ, ArchHermSpace F₀ N)) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) ei
        have hstep1 : (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ArchHermSpace F₀ N)
            g (fullSimplex (d + 1)) x ei : ArchHermSpace F₀ N) =
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ArchHermSpace F₀ N)
              (coneSimplexMap P) x ei : ArchHermSpace F₀ N) := by
          have h := congrArg (fun L ↦ (L ei : ArchHermSpace F₀ N)) hmf_eq
          exact h
        rw [hstep1, ← hsub]
        have hev : (Subtype.val ∘ coneSimplexMap P) =ᶠ[𝓝 x] coneSimplexAmbient P :=
          Filter.eventually_of_mem (mem_nhdsSet_iff_forall.mp (coneSimplex_nhds P) x hx)
            fun y hy ↦ by
              have hy' : coneSimplexAmbient P y ∈
                  (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := hy
              simp only [Function.comp_apply, coneSimplexMap, hy', ↓reduceDIte]
        rw [mfderiv_eq_fderiv, hev.fderiv_eq, hfd_amb.fderiv]
        change ∑ j : Fin (d + 1), (EuclideanSpace.single i (1 : ℝ)).ofLp j • v j = v i
        simp [EuclideanSpace.single]
      let e : Fin (d + 1) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) x :=
        fun i ↦ EuclideanSpace.single i 1
      change mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ArchHermSpace F₀ N) g
        (fullSimplex (d + 1)) ω x e = 0
      rw [mpullbackWithin_apply]
      change poincareHomotopy (P k₀).1 η (g x).1
        (fun i ↦ mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ArchHermSpace F₀ N)
          g (fullSimplex (d + 1)) x (EuclideanSpace.single i 1)) = 0
      rw [hx_eq]
      have harg : (fun i : Fin (d + 1) ↦
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, ArchHermSpace F₀ N)
            g (fullSimplex (d + 1)) x (EuclideanSpace.single i 1) : ArchHermSpace F₀ N)) = v :=
        funext hmf_vec
      rw [harg]
      by_cases hall : ∀ i : Fin (d + 1), c i = 0
      · have h0 : coneSimplexAmbient P x = (P k₀).1 :=
          sub_eq_zero.mp (hrad.trans (Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul]))
        rw [h0, poincareHomotopy_self]; rfl
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        let α := poincareHomotopy (P k₀).1 η (coneSimplexAmbient P x)
        have hlin : (α.curryLeft (∑ i : Fin (d + 1), c i • v i)) (v ∘ i₀.succAbove) =
            ∑ i : Fin (d + 1), c i * α (Fin.cons (v i) (v ∘ i₀.succAbove)) := by
          rw [map_sum, ContinuousAlternatingMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; rfl
        have hzero' : ∑ i : Fin (d + 1), c i * α (Fin.cons (v i) (v ∘ i₀.succAbove)) = 0 := by
          rw [← hlin]
          have h := congrArg (fun β : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ ↦
              β (v ∘ i₀.succAbove))
            (curryLeft_poincareHomotopy_sub_eq_zero (P k₀).1 η (coneSimplexAmbient P x))
          rwa [hrad] at h
        have hsingle : ∑ i : Fin (d + 1), c i * α (Fin.cons (v i) (v ∘ i₀.succAbove)) =
            c i₀ * α (Fin.cons (v i₀) (v ∘ i₀.succAbove)) := by
          refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          have hdup : α (Fin.cons (v (i₀.succAbove j)) (v ∘ i₀.succAbove)) = 0 :=
            α.map_eq_zero_of_eq _ (i := 0) (j := j.succ) (by simp) (Fin.succ_ne_zero j).symm
          rw [hdup, mul_zero]
        rw [hsingle] at hzero'
        let σ : Equiv.Perm (Fin (d + 1)) :=
          Equiv.ofBijective (Fin.cons i₀ i₀.succAbove)
            ⟨fun a b hab ↦ by
              rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
                rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
              · rfl
              · simp only [Fin.cons_zero, Fin.cons_succ] at hab
                exact absurd hab.symm (i₀.succAbove_ne b')
              · simp only [Fin.cons_zero, Fin.cons_succ] at hab
                exact absurd hab (i₀.succAbove_ne a')
              · simp only [Fin.cons_succ] at hab
                exact congrArg Fin.succ (i₀.succAbove_right_injective hab),
             fun y ↦ by
              by_cases hy : y = i₀
              · exact ⟨0, hy.symm⟩
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
                exact ⟨j.succ, rfl⟩⟩
        have hcons_eq : Fin.cons (v i₀) (v ∘ i₀.succAbove) = v ∘ σ :=
          funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
        rw [hcons_eq] at hzero'
        have hperm : α (v ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * α v := by
          change α.toAlternatingMap (v ∘ σ) = _
          rw [α.toAlternatingMap.map_perm v σ, Units.smul_def, zsmul_eq_mul]; rfl
        rw [hperm] at hzero'
        have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero').resolve_left hi₀)).resolve_left hsign_ne

/-- Constant value `c_BT(S)` of the closed `0`-form `cechDiffForm (btForm ... m 0 _)`
(`\label{def:br-btf-bt}`). -/
@[expose]
def btConst {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (T : Fin (m + 2) → VoronoiFace F₀ N) : ℝ :=
  cechDiffForm (btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m)) T
    (archConeBasepoint F₀ N).1 0

/-- `cechDiffForm (btForm ... m 0 _) T` is the constant `0`-form `btConst φ T` on `ArchPosCone`
(`\label{prop:br-btf-const}`). -/
theorem cechDiffForm_btForm_top_const (hN : 1 ≤ N) {m : ℕ}
    (φ : InvCartanForm F₀ N (m + 1)) (T : Fin (m + 2) → VoronoiFace F₀ N)
    (P : ArchPosCone F₀ N) :
    cechDiffForm (btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m)) T P.1 =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (ArchHermSpace F₀ N) (Fin 0) (btConst φ T) := by
  obtain ⟨hcd, hd, _, _⟩ := btForm_spec hN φ m 0 (Nat.add_zero m)
  have hdiff_cd : ContDiffOn ℝ 1
      (cechDiffForm (btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m)) T)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    ContDiffOn.sum fun j _ ↦
      (contDiffOn_const (c := (-1 : ℝ) ^ (j : ℕ))).smul (hcd (T ∘ j.succAbove))
  have hcl : ∀ x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      extDeriv (cechDiffForm (btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m)) T) x = 0 :=
    fun x hx ↦ by
      rw [extDeriv_cechDiffForm hcd T hx]
      cases m with
      | zero =>
          have h1 : ∀ j : Fin 2, extDeriv (btForm (invSmoothFormAmb φ) 0 0 (Nat.add_zero 0)
              (T ∘ j.succAbove)) x = invSmoothFormAmb φ x := fun j ↦ by
            simpa using hd (T ∘ j.succAbove) x hx
          unfold cechDiffForm; simp_rw [h1]; rw [Fin.sum_univ_two]; simp
      | succ m' =>
          have h1 : ∀ j : Fin (m' + 3),
              extDeriv (btForm (invSmoothFormAmb φ) (m' + 1) 0 (Nat.add_zero (m' + 1))
                (T ∘ j.succAbove)) x =
              cechDiffForm (btForm (invSmoothFormAmb φ) m' 1 (by omega)) (T ∘ j.succAbove) x :=
            fun j ↦ hd (T ∘ j.succAbove) x hx
          unfold cechDiffForm; simp_rw [h1]; exact cechDiffForm_cechDiffForm _ T x
  have hsub := ((convex_archPosConeOpens F₀ N).starConvex
      (archConeBasepoint F₀ N).2).poincareHomotopy_extDeriv_eq_sub
    (archPosConeOpens F₀ N).isOpen hdiff_cd P.2
  have h0 : poincareHomotopy (archConeBasepoint F₀ N).1
      (extDeriv (cechDiffForm (btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m)) T)) P.1 = 0 := by
    rw [poincareHomotopy_congr (ω₂ := 0) fun y hy ↦
        hcl y ((convex_archPosConeOpens F₀ N).segment_subset (archConeBasepoint F₀ N).2 P.2 hy),
      poincareHomotopy_zero, Pi.zero_apply]
  rw [h0] at hsub
  have heq := (sub_eq_zero.mp hsub.symm)
  ext v
  have hv : v = 0 := Subsingleton.elim v 0
  rw [heq, hv, ContinuousAlternatingMap.constOfIsEmpty_apply]; rfl

/-- **Telescoping Stokes Identification**: `btConst φ` equals
`(-1)^{(m+1)(m+2)/2} • cechPullback (toHomog (cochainOfRoughFormCong (invSmoothForm φ).1))`
(`\label{thm:br-btf-stokes}`). -/
private theorem barPrefix_of_ratios {G : Type*} [Group G] {r : ℕ} (h : Fin (r + 1) → G)
    (j : Fin (r + 1)) :
    barPrefix (fun i : Fin r ↦ (h i.castSucc)⁻¹ * h i.succ) j = (h 0)⁻¹ * h j := by
  induction r with
  | zero =>
      fin_cases j
      change (1 : G) = (h 0)⁻¹ * h 0
      exact (inv_mul_cancel (h 0)).symm
  | succ r ih =>
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · change (1 : G) = (h 0)⁻¹ * h 0
        exact (inv_mul_cancel (h 0)).symm
      · change ((h 0)⁻¹ * h 1) *
          barPrefix (fun i : Fin r ↦ (h i.succ.castSucc)⁻¹ * h i.succ.succ) k = (h 0)⁻¹ * h k.succ
        have hfn : (fun i : Fin r ↦ (h i.succ.castSucc)⁻¹ * h i.succ.succ) =
            fun i : Fin r ↦ ((h ∘ Fin.succ) i.castSucc)⁻¹ * (h ∘ Fin.succ) i.succ :=
          funext fun i ↦ by simp only [Function.comp_apply, Fin.succ_castSucc]
        rw [hfn, ih (h ∘ Fin.succ)]
        change ((h 0)⁻¹ * h 1) * ((h 1)⁻¹ * h k.succ) = (h 0)⁻¹ * h k.succ
        group

private theorem integral_coneSimplex_btForm_eq_zero {m p d : ℕ} (h : p + d = m)
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (P : Fin (d + 1) → ArchPosCone F₀ N) (S : Fin (p + 1) → VoronoiFace F₀ N)
    (hv0 : P 0 = faceOrbitBasepoint (S (Fin.last p))) :
    (coneSimplex P).integral (fun Q : ArchPosCone F₀ N ↦ btForm ω₀ p d h S Q.1) = 0 := by
  cases p with
  | zero =>
      have hd : d = m := by omega
      subst hd
      have h0 := integral_coneSimplex_poincareHomotopy_eq_zero P 0 ω₀
      have hlast0 : S (Fin.last 0) = S 0 := rfl
      rw [hlast0] at hv0
      simpa [btForm, hv0] using h0
  | succ p' =>
      have h0 := integral_coneSimplex_poincareHomotopy_eq_zero P 0
        (cechDiffForm (btForm ω₀ p' (d + 1) (by omega)) S)
      simpa [btForm, btStep, hv0] using h0

private theorem btForm_zero_eq {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (S : Fin 1 → VoronoiFace F₀ N) :
    btForm ω₀ 0 m (Nat.zero_add m) S = poincareHomotopy (faceOrbitBasepoint (S 0)).1 ω₀ := rfl

private theorem btConst_step0 (_hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (T : Fin (m + 2) → VoronoiFace F₀ N) :
    (coneSimplex (fun i : Fin (m + 2) ↦ faceOrbitBasepoint (T i))).integral (invSmoothForm φ).1 =
      (coneSimplex (fun i : Fin (m + 1) ↦
          faceOrbitBasepoint (T ⟨1 + (i : ℕ), by omega⟩))).integral
        (fun Q ↦ btForm (invSmoothFormAmb φ) 0 m (Nat.zero_add m) (fun _ : Fin 1 ↦ T 0) Q.1) := by
  let P : Fin (m + 2) → ArchPosCone F₀ N := fun i ↦ faceOrbitBasepoint (T i)
  let β₀ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ m :=
    fun Q ↦ btForm (invSmoothFormAmb φ) 0 m (Nat.zero_add m) (fun _ : Fin 1 ↦ T 0) Q.1
  have hβ₀_cd : ContDiffOn ℝ 1
      (btForm (invSmoothFormAmb φ) 0 m (Nat.zero_add m) (fun _ : Fin 1 ↦ T 0))
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
    rw [btForm_zero_eq]
    exact ((convex_archPosConeOpens F₀ N).starConvex
      (faceOrbitBasepoint (T 0)).2).contDiffOn_poincareHomotopy
      (archPosConeOpens F₀ N).isOpen (contDiffOn_invSmoothFormAmb φ)
  have hβ₀_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 β₀ :=
    (isSmoothForm_opens_iff (fun _ ↦ rfl)).mpr hβ₀_cd
  have hdβ₀ : mextDeriv β₀ = (invSmoothForm φ).1 := by
    ext Q v
    rw [mextDeriv_opens_eq_extDeriv
      (ω₀ := btForm (invSmoothFormAmb φ) 0 m (Nat.zero_add m) (fun _ : Fin 1 ↦ T 0))
      (fun _ ↦ rfl) Q, btForm_zero_eq]
    have hex := ((convex_archPosConeOpens F₀ N).starConvex
      (faceOrbitBasepoint (T 0)).2).extDeriv_poincareHomotopy
      (archPosConeOpens F₀ N).isOpen (contDiffOn_invSmoothFormAmb φ)
      (fun _ hy ↦ extDeriv_invSmoothFormAmb_eq_zero φ hy) Q.2
    rw [hex, invSmoothFormAmb_eq]
  rw [← hdβ₀, SmoothSimplex.integral_mextDeriv _ hβ₀_sm, Fin.sum_univ_succ]
  have hsum0 : ∑ i : Fin (m + 1),
      ((-1 : ℝ) ^ ((i.succ : ℕ))) •
        SmoothSimplex.integral
          (((smoothSingularSubcomplex 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N)).toSSet.δ i.succ)
            (coneSimplex P)) β₀ = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [delta_coneSimplex]
    have hv0 : (P ∘ j.succ.succAbove) 0 = faceOrbitBasepoint (T 0) := by simp [P]
    have h0 := integral_coneSimplex_btForm_eq_zero (Nat.zero_add m) (invSmoothFormAmb φ)
      (P ∘ j.succ.succAbove) (fun _ : Fin 1 ↦ T 0) hv0
    exact (congrArg (((-1 : ℝ) ^ ((j.succ : ℕ))) • ·) h0).trans (smul_zero _)
  rw [hsum0, add_zero, Fin.val_zero, pow_zero, one_smul, delta_coneSimplex]
  exact congrArg (fun Q ↦ (coneSimplex Q).integral β₀)
    (funext fun i ↦ congrArg P (Fin.ext (by simp; omega)))

private theorem btConst_step_ind (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (T : Fin (m + 2) → VoronoiFace F₀ N) (p d : ℕ) (h : p + (d + 1) = m) :
    let P : Fin (m + 2) → ArchPosCone F₀ N := fun i ↦ faceOrbitBasepoint (T i)
    let tailVert (k r : ℕ) (hk : k + r = m + 1) : Fin (r + 1) → ArchPosCone F₀ N :=
      fun i ↦ P ⟨k + (i : ℕ), by omega⟩
    let headFace (r : ℕ) (hr : r ≤ m) : Fin (r + 1) → VoronoiFace F₀ N :=
      fun i ↦ T ⟨(i : ℕ), by omega⟩
    (coneSimplex (tailVert (p + 1) (d + 1) (by omega))).integral
        (fun Q ↦ btForm (invSmoothFormAmb φ) p (d + 1) h (headFace p (by omega)) Q.1) =
      (-1 : ℝ) ^ (p + 1) *
        (coneSimplex (tailVert (p + 2) d (by omega))).integral
          (fun Q ↦ btForm (invSmoothFormAmb φ) (p + 1) d (by omega)
            (headFace (p + 1) (by omega)) Q.1) := by
  intro P tailVert headFace
  obtain ⟨hcd_p, _, _, _⟩ := btForm_spec hN φ p (d + 1) h
  obtain ⟨hcd_p1, hd_p1, _, _⟩ := btForm_spec hN φ (p + 1) d (by omega)
  let σ := coneSimplex (tailVert (p + 1) (d + 1) (by omega))
  let βp1 : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ d :=
    fun Q ↦ btForm (invSmoothFormAmb φ) (p + 1) d (by omega) (headFace (p + 1) (by omega)) Q.1
  have hβp1_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 βp1 :=
    (isSmoothForm_opens_iff (fun _ ↦ rfl)).mpr (hcd_p1 _)
  have hdiff_eq : mextDeriv βp1 =
      fun Q ↦ cechDiffForm (btForm (invSmoothFormAmb φ) p (d + 1) h)
        (headFace (p + 1) (by omega)) Q.1 := by
    ext Q v
    rw [mextDeriv_opens_eq_extDeriv
      (ω₀ := btForm (invSmoothFormAmb φ) (p + 1) d (by omega) (headFace (p + 1) (by omega)))
      (fun _ ↦ rfl) Q]
    exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ ↦ α v)
      (hd_p1 (headFace (p + 1) (by omega)) Q.1 Q.2)
  have hstokes_L : σ.integral (mextDeriv βp1) =
      (coneSimplex (tailVert (p + 2) d (by omega))).integral βp1 := by
    rw [SmoothSimplex.integral_mextDeriv _ hβp1_sm, Fin.sum_univ_succ]
    have hsum0 : ∑ j : Fin (d + 1),
        ((-1 : ℝ) ^ ((j.succ : ℕ))) •
          SmoothSimplex.integral
            (((smoothSingularSubcomplex 𝓘(ℝ, ArchHermSpace F₀ N)
              (ArchPosCone F₀ N)).toSSet.δ j.succ) σ) βp1 = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [σ]
      rw [delta_coneSimplex]
      have hv0 : (tailVert (p + 1) (d + 1) (by omega) ∘ j.succ.succAbove) 0 =
          faceOrbitBasepoint (headFace (p + 1) (by omega) (Fin.last (p + 1))) := by
        simp [tailVert, headFace, P]
      have h0 := integral_coneSimplex_btForm_eq_zero (by omega : p + 1 + d = m)
        (invSmoothFormAmb φ) (tailVert (p + 1) (d + 1) (by omega) ∘ j.succ.succAbove)
        (headFace (p + 1) (by omega)) hv0
      exact (congrArg (((-1 : ℝ) ^ ((j.succ : ℕ))) • ·) h0).trans (smul_zero _)
    rw [hsum0, add_zero, Fin.val_zero, pow_zero, one_smul]
    dsimp only [σ]
    rw [delta_coneSimplex]
    exact congrArg (fun Q ↦ (coneSimplex Q).integral βp1)
      (funext fun i ↦ congrArg P (Fin.ext (by simp only [Fin.succAbove_zero, Fin.val_succ]; omega)))
  have hcech_R : σ.integral (mextDeriv βp1) =
      (-1 : ℝ) ^ (p + 1) * σ.integral
        (fun Q ↦ btForm (invSmoothFormAmb φ) p (d + 1) h (headFace p (by omega)) Q.1) := by
    rw [hdiff_eq]
    let term (j : Fin (p + 2)) :
        RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (d + 1) :=
      fun Q ↦ (-1 : ℝ) ^ (j : ℕ) •
        btForm (invSmoothFormAmb φ) p (d + 1) h (headFace (p + 1) (by omega) ∘ j.succAbove) Q.1
    have hsum_eq : (fun Q : ArchPosCone F₀ N ↦ cechDiffForm
        (btForm (invSmoothFormAmb φ) p (d + 1) h) (headFace (p + 1) (by omega)) Q.1) =
        ∑ j : Fin (p + 2), term j :=
      funext fun Q ↦ (Finset.sum_apply Q Finset.univ term).symm
    rw [hsum_eq]
    have hterm_cont : ∀ j : Fin (p + 2), IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 0 (term j) :=
      fun j ↦ ((isSmoothForm_opens_iff (ω₀ := fun x ↦ (-1 : ℝ) ^ (j : ℕ) •
        btForm (invSmoothFormAmb φ) p (d + 1) h (headFace (p + 1) (by omega) ∘ j.succAbove) x)
        (fun _ ↦ rfl)).mpr
          ((contDiffOn_const (c := (-1 : ℝ) ^ (j : ℕ))).smul (hcd_p _))).of_le bot_le
    have hsum_int : ∀ s : Finset (Fin (p + 2)),
        σ.integral (∑ j ∈ s, term j) = ∑ j ∈ s, σ.integral (term j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [SmoothSimplex.integral_zero]
      | @insert j s hjs ihs =>
          rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
            SmoothSimplex.integral_add σ (hterm_cont j)
              (IsSmoothForm.sum term s fun _ _ ↦ hterm_cont _), ihs]
    rw [hsum_int Finset.univ, Fin.sum_univ_castSucc]
    have hinit_zero : ∀ j : Fin (p + 1), σ.integral (term j.castSucc) = 0 := fun j ↦ by
      let ωj : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (d + 1) :=
        fun Q ↦ btForm (invSmoothFormAmb φ) p (d + 1) h
          (headFace (p + 1) (by omega) ∘ j.castSucc.succAbove) Q.1
      have hsm : term j.castSucc = (-1 : ℝ) ^ (j : ℕ) • ωj := by funext Q; rfl
      rw [hsm, SmoothSimplex.integral_smul]
      have hlast_eq : (headFace (p + 1) (by omega) ∘ j.castSucc.succAbove) (Fin.last p) =
          T ⟨p + 1, by omega⟩ := by
        simp only [Function.comp_apply, headFace]
        congr 1; apply Fin.ext
        rw [Fin.succAbove_of_le_castSucc _ _ (by
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]; omega)]
        simp
      have hv0 : tailVert (p + 1) (d + 1) (by omega) 0 =
          faceOrbitBasepoint
            ((headFace (p + 1) (by omega) ∘ j.castSucc.succAbove) (Fin.last p)) := by
        rw [hlast_eq]; simp [tailVert, P]
      have hint0 : σ.integral ωj = 0 :=
        integral_coneSimplex_btForm_eq_zero h (invSmoothFormAmb φ)
          (tailVert (p + 1) (d + 1) (by omega))
          (headFace (p + 1) (by omega) ∘ j.castSucc.succAbove) hv0
      rw [hint0, smul_zero]
    rw [Finset.sum_eq_zero (fun j _ ↦ hinit_zero j), zero_add]
    have hlast_face : headFace (p + 1) (by omega) ∘ (Fin.last (p + 1)).succAbove =
        headFace p (by omega) := funext fun i ↦ by
      simp [headFace, Fin.succAbove_last]
    let ωlast : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (d + 1) :=
      fun Q ↦ btForm (invSmoothFormAmb φ) p (d + 1) h (headFace p (by omega)) Q.1
    have hsm : term (Fin.last (p + 1)) = (-1 : ℝ) ^ (p + 1) • ωlast := by
      ext Q v
      change ((-1 : ℝ) ^ (p + 1) • btForm (invSmoothFormAmb φ) p (d + 1) h
        (headFace (p + 1) (by omega) ∘ (Fin.last (p + 1)).succAbove) Q.1) v =
        ((-1 : ℝ) ^ (p + 1) • btForm (invSmoothFormAmb φ) p (d + 1) h
          (headFace p (by omega)) Q.1) v
      rw [hlast_face]
    rw [hsm, SmoothSimplex.integral_smul]; rfl
  have hmul := hcech_R.symm.trans hstokes_L
  have hsign_sq : (-1 : ℝ) ^ (p + 1) * (-1 : ℝ) ^ (p + 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc σ.integral (fun Q ↦ btForm (invSmoothFormAmb φ) p (d + 1) h (headFace p (by omega)) Q.1)
      = (-1 : ℝ) ^ (p + 1) * ((-1 : ℝ) ^ (p + 1) *
          σ.integral (fun Q ↦ btForm (invSmoothFormAmb φ) p (d + 1) h
            (headFace p (by omega)) Q.1)) := by rw [← mul_assoc, hsign_sq, one_mul]
    _ = (-1 : ℝ) ^ (p + 1) * (coneSimplex (tailVert (p + 2) d (by omega))).integral βp1 := by
        rw [hmul]

private theorem btForm_eval_last_eq_zero {m : ℕ}
    (ω₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (S : Fin (m + 1) → VoronoiFace F₀ N) :
    btForm ω₀ m 0 (Nat.add_zero m) S (faceOrbitBasepoint (S (Fin.last m))).1 = 0 := by
  cases m with
  | zero => exact poincareHomotopy_self _ _
  | succ m' => exact poincareHomotopy_self _ _

private theorem cechPullback_invSmoothForm_eq_integral {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (T : Fin (m + 2) → VoronoiFace F₀ N) :
    cechPullback (toHomog (cochainOfRoughFormCong (invSmoothForm φ).1)) T =
      (coneSimplex (fun i : Fin (m + 2) ↦ faceOrbitBasepoint (T i))).integral
        (invSmoothForm φ).1 := by
  let P : Fin (m + 2) → ArchPosCone F₀ N := fun i ↦ faceOrbitBasepoint (T i)
  change (coneSimplex (fun j ↦ archConeAct (archEmbed F₀ N
    (barPrefix (fun i : Fin (m + 1) ↦
      (faceOrbitProj (T i.castSucc))⁻¹ * faceOrbitProj (T i.succ)) j).1.1)
    (archConeBasepoint F₀ N))).integral (invSmoothForm φ).1 =
    (coneSimplex P).integral (invSmoothForm φ).1
  let g₀ : congElem F₀ N := faceOrbitProj (T 0)
  have hbar : ∀ j : Fin (m + 2),
      archConeAct (archEmbed F₀ N g₀.1.1)
        (archConeAct (archEmbed F₀ N (barPrefix
          (fun i : Fin (m + 1) ↦ (faceOrbitProj (T i.castSucc))⁻¹ * faceOrbitProj (T i.succ))
            j).1.1) (archConeBasepoint F₀ N)) = P j := fun j ↦ by
    rw [barPrefix_of_ratios (fun i ↦ faceOrbitProj (T i)) j, ← archConeAct_mul, ← map_mul]
    change archConeAct (archEmbed F₀ N (g₀ * (g₀⁻¹ * faceOrbitProj (T j))).1.1) _ = _
    rw [mul_inv_cancel_left]; rfl
  have hmap : coneSimplex P =
      (smoothSingularSubcomplexMap (archConeAct (archEmbed F₀ N g₀.1.1))
        (contMDiff_archConeAct _)).app (op ⦋m + 1⦌)
        (coneSimplex (fun j ↦ archConeAct (archEmbed F₀ N
          (barPrefix (fun i : Fin (m + 1) ↦
            (faceOrbitProj (T i.castSucc))⁻¹ * faceOrbitProj (T i.succ)) j).1.1)
          (archConeBasepoint F₀ N))) := by
    rw [map_archConeAct_coneSimplex]; exact congrArg coneSimplex (funext fun j ↦ (hbar j).symm)
  rw [hmap, SmoothSimplex.integral_smoothSingularSubcomplexMap_app]
  have hinv :=
    congrArg Subtype.val (mpullback_archConeAct_invSmoothForm (archEmbed F₀ N g₀.1.1) φ)
  rw [SmoothForm.coe_mpullback] at hinv
  rw [hinv]

private theorem btConst_eval_top (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (T : Fin (m + 2) → VoronoiFace F₀ N) :
    (coneSimplex (fun i : Fin 1 ↦
        faceOrbitBasepoint (T ⟨m + 1 + (i : ℕ), by omega⟩))).integral
      (fun Q ↦ btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m)
        (fun i : Fin (m + 1) ↦ T ⟨(i : ℕ), by omega⟩) Q.1) =
      (-1 : ℝ) ^ (m + 1) * btConst φ T := by
  let P : Fin (m + 2) → ArchPosCone F₀ N := fun i ↦ faceOrbitBasepoint (T i)
  let headM : Fin (m + 1) → VoronoiFace F₀ N := fun i ↦ T ⟨(i : ℕ), by omega⟩
  have h0sim : coneSimplex (fun i : Fin 1 ↦ P ⟨m + 1 + (i : ℕ), by omega⟩) =
      (SmoothSimplex.equiv₀ 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N)).symm
        (P (Fin.last (m + 1))) := by
    ext z : 1; apply Subtype.ext
    rw [coe_coneSimplex_apply, SmoothSimplex.toContinuousMap_equiv₀_symm_apply, Fin.sum_univ_one,
      fullSimplexEquivStdSimplex_weights_zero]
    simp [P, Fin.last]
  rw [h0sim, RoughForm.eq_ofFunction (fun Q : ArchPosCone F₀ N ↦
      btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) headM Q.1),
    SmoothSimplex.integral_equiv₀_symm_ofFunction]
  have hconst := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 0]→L[ℝ] ℝ ↦ α 0)
    (cechDiffForm_btForm_top_const hN φ T (P (Fin.last (m + 1))))
  rw [ContinuousAlternatingMap.constOfIsEmpty_apply] at hconst
  unfold cechDiffForm at hconst
  rw [ContinuousAlternatingMap.sum_apply, Fin.sum_univ_castSucc] at hconst
  have hinit0 : ∀ j : Fin (m + 1),
      ((-1 : ℝ) ^ (j : ℕ) • btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m)
        (T ∘ j.castSucc.succAbove) (P (Fin.last (m + 1))).1) 0 = 0 := fun j ↦ by
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hlast : (T ∘ j.castSucc.succAbove) (Fin.last m) = T (Fin.last (m + 1)) := by
      simp only [Function.comp_apply]
      congr 1; apply Fin.ext
      rw [Fin.succAbove_of_le_castSucc _ _ (by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]; omega)]
      simp
    have hpt : (P (Fin.last (m + 1))).1 =
        (faceOrbitBasepoint ((T ∘ j.castSucc.succAbove) (Fin.last m))).1 := by
      rw [hlast]
    rw [hpt, btForm_eval_last_eq_zero]
    simp
  simp only [Fin.val_castSucc, Fin.val_last] at hconst
  rw [Finset.sum_eq_zero (fun j _ ↦ hinit0 j), zero_add, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul] at hconst
  have hlast_T : T ∘ (Fin.last (m + 1)).succAbove = headM :=
    funext fun i ↦ congrArg T (Fin.ext (by simp [Fin.succAbove_last]))
  have hlast_eq : btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m)
      (T ∘ (Fin.last (m + 1)).succAbove) (P (Fin.last (m + 1))).1 0 =
      btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) headM (P (Fin.last (m + 1))).1 0 :=
    congrArg (fun S ↦ btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) S
      (P (Fin.last (m + 1))).1 0) hlast_T
  rw [hlast_eq] at hconst
  have hsign_sq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) headM (P (Fin.last (m + 1))).1 0
      = (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) *
          btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) headM (P (Fin.last (m + 1))).1 0) := by
        rw [← mul_assoc, hsign_sq, one_mul]
    _ = (-1 : ℝ) ^ (m + 1) * btConst φ T := by rw [hconst]

theorem btConst_eq_signed_cochain (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (T : Fin (m + 2) → VoronoiFace F₀ N) :
    btConst φ T = (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) *
      cechPullback (toHomog (cochainOfRoughFormCong (invSmoothForm φ).1)) T := by
  rw [cechPullback_invSmoothForm_eq_integral φ T]
  let P : Fin (m + 2) → ArchPosCone F₀ N := fun i ↦ faceOrbitBasepoint (T i)
  let tailVert (k d : ℕ) (hk : k + d = m + 1) : Fin (d + 1) → ArchPosCone F₀ N :=
    fun i ↦ P ⟨k + (i : ℕ), by omega⟩
  let headFace (p : ℕ) (hp : p ≤ m) : Fin (p + 1) → VoronoiFace F₀ N :=
    fun i ↦ T ⟨(i : ℕ), by omega⟩
  have hchain : ∀ (p d : ℕ) (h : p + d = m),
      (coneSimplex P).integral (invSmoothForm φ).1 =
        (-1 : ℝ) ^ (p * (p + 1) / 2) *
          (coneSimplex (tailVert (p + 1) d (by omega))).integral
            (fun Q ↦ btForm (invSmoothFormAmb φ) p d h (headFace p (by omega)) Q.1) := by
    intro p
    induction p with
    | zero =>
        intro d h
        have hd : d = m := by omega
        subst hd
        have hf0 : headFace 0 (Nat.zero_le d) = fun _ : Fin 1 ↦ T 0 := by
          funext i; fin_cases i; rfl
        simpa [hf0, tailVert] using btConst_step0 hN φ T
    | succ p ih =>
        intro d h
        rw [ih (d + 1) (by omega), btConst_step_ind hN φ T p d (by omega), ← mul_assoc, ← pow_add]
        congr 2
        have htri : p * (p + 1) / 2 + (p + 1) = (p + 1) * (p + 1 + 1) / 2 := by
          have h1 : (p + 1) * (p + 1 + 1) = p * (p + 1) + 2 * (p + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by omega)]
        exact htri
  have htop := hchain m 0 (Nat.add_zero m)
  rw [btConst_eval_top hN φ T, ← mul_assoc, ← pow_add] at htop
  have htri : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
    have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega)]
  rw [htri] at htop
  have hsign_sq : (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) * (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) = 1 := by
    rw [← mul_pow]; norm_num
  calc btConst φ T
      = (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) *
          ((-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) * btConst φ T) := by
          rw [← mul_assoc, hsign_sq, one_mul]
    _ = (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) * (coneSimplex P).integral (invSmoothForm φ).1 := by
          rw [← htop]

end BottTuPrimitive

/-! ### 2. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `btForm_spec` and `btConst_eq_signed_cochain`
(`\label{prop:br-btf-ground}`). -/
theorem ground_bott_tu_forms (φ : InvCartanForm ℚ 12 2)
    (T : Fin 3 → VoronoiFace ℚ 12) :
    btConst φ T = (-1 : ℝ) ^ 3 *
      cechPullback (toHomog (cochainOfRoughFormCong (invSmoothForm φ).1)) T := by
  simpa using btConst_eq_signed_cochain (by omega : 1 ≤ 12) φ T

end PaperLib.Algebra.KTheory.BorelRegulator.BottTuForms

end
