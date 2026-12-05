module

public import PaperLib.Geometry.Complex.Analytic.AnalyticSet
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Vieta
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Analytic.Multiset
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.Polynomial.RootSum
import TauCeti.Analysis.Polynomial.SimpleRoots.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower

/-!
# Bounded Weierstrass Projections and Analyticity of Proper Base Images

In fiber-first coordinates `Fin (c + m) → ℂ ≃ (Fin c → ℂ) × (Fin m → ℂ)`, `IsWeierstrassBounded`
models complex-analytic subsets `Z` of `weierstrassCylinder c m B w₀ R` whose fiber coordinates
satisfy monic polynomials over `B` with roots in `closedBall (w₀ q) (R q / 2)`. Under standard Lean
axioms, we prove relative closedness of `baseCoords c m '' Z` in `B`, fiber finiteness, holomorphy
of symmetric functions over filtered multiset root products (`piRoots`), the bounded Weierstrass
Remmert projection theorem, and the general-position Weierstrass dimension-reduction step.

## Main declarations
* `ComplexAnalytic.fiberCoords`, `ComplexAnalytic.baseCoords`, `ComplexAnalytic.splitCoords`,
  `ComplexAnalytic.weierstrassCylinder`, `ComplexAnalytic.liftBaseEquiv`
* `ComplexAnalytic.IsWeierstrassBounded`, `ComplexAnalytic.piRoots`,
  `ComplexAnalytic.analyticAt_sum_map_piRoots_filter`,
  `ComplexAnalytic.analyticAt_prod_map_piRoots_filter`
* `ComplexAnalytic.IsWeierstrassBounded.isComplexAnalyticSetIn_image_baseCoords`,
  `ComplexAnalytic.IsWeierstrassBounded.exists_step_of_notMem_interior`
-/

public section

open Complex Filter Function Metric Polynomial Real Set Topology
open ContinuousLinearMap (proj)
open PaperLib.Geometry.Complex.Analytic (ComplexAnalyticAt IsComplexAnalyticSet
  IsComplexAnalyticSetIn complexAnalyticAt_empty
  complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero isComplexAnalyticSetIn_empty
  isComplexAnalyticSetIn_iff isComplexAnalyticSetIn_iff_closure_inter_eq_and_forall_mem)
open TauCeti (analyticAt_circleIntegral analyticAt_esymm_of_forall_analyticAt_sum_map_pow)
open TauCeti.Polynomial (analyticAt_eval_monicOfCoeff analyticAt_linearMap_monicOfCoeff
  eval_monicOfCoeff monic_monicOfCoeff monicOfCoeff monicOfCoeff_coeff natDegree_monicOfCoeff)

namespace ComplexAnalytic

/-! ### 1. Fiber-first coordinate split and Weierstrass cylinders -/
/-- First `c` fiber coordinates of `v : Fin (c + m) → ℂ`. -/
def fiberCoords (c m : ℕ) (v : Fin (c + m) → ℂ) : Fin c → ℂ := fun j ↦ v (Fin.castAdd m j)

/-- Remaining `m` base coordinates of `v : Fin (c + m) → ℂ`. -/
def baseCoords (c m : ℕ) (v : Fin (c + m) → ℂ) : Fin m → ℂ := fun i ↦ v (Fin.natAdd c i)

/-- Continuous `ℂ`-linear equivalence splitting `Fin (c + m) → ℂ` into fiber and base parts. -/
noncomputable def splitCoords (c m : ℕ) : (Fin (c + m) → ℂ) ≃L[ℂ] (Fin c → ℂ) × (Fin m → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.pi fun j ↦ proj (Fin.castAdd m j)).prod
      (ContinuousLinearMap.pi fun i ↦ proj (Fin.natAdd c i)))
    (ContinuousLinearMap.pi fun k ↦ Fin.addCases
      (fun j ↦ (proj j).comp (ContinuousLinearMap.fst ℂ _ _))
      (fun i ↦ (proj i).comp (ContinuousLinearMap.snd ℂ _ _)) k)
    (fun v ↦ funext fun k ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k)
    (fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
section SplitAPI
variable (c m : ℕ)
@[simp] theorem fiberCoords_apply (v : Fin (c + m) → ℂ) (j : Fin c) :
    fiberCoords c m v j = v (Fin.castAdd m j) := by rfl

@[simp] theorem baseCoords_apply (v : Fin (c + m) → ℂ) (i : Fin m) :
    baseCoords c m v i = v (Fin.natAdd c i) := by rfl

theorem splitCoords_apply (v : Fin (c + m) → ℂ) :
    splitCoords c m v = (fiberCoords c m v, baseCoords c m v) := by rfl

@[simp] theorem splitCoords_apply_fst (v : Fin (c + m) → ℂ) :
    (splitCoords c m v).1 = fiberCoords c m v := by rfl

@[simp] theorem splitCoords_apply_snd (v : Fin (c + m) → ℂ) :
    (splitCoords c m v).2 = baseCoords c m v := by rfl

@[simp] theorem splitCoords_symm_castAdd (p : (Fin c → ℂ) × (Fin m → ℂ)) (j : Fin c) :
    (splitCoords c m).symm p (Fin.castAdd m j) = p.1 j := by simp [splitCoords]

@[simp] theorem splitCoords_symm_natAdd (p : (Fin c → ℂ) × (Fin m → ℂ)) (i : Fin m) :
    (splitCoords c m).symm p (Fin.natAdd c i) = p.2 i := by simp [splitCoords]

@[simp] theorem fiberCoords_splitCoords_symm (p : (Fin c → ℂ) × (Fin m → ℂ)) :
    fiberCoords c m ((splitCoords c m).symm p) = p.1 := funext fun _ ↦ by simp

@[simp] theorem baseCoords_splitCoords_symm (p : (Fin c → ℂ) × (Fin m → ℂ)) :
    baseCoords c m ((splitCoords c m).symm p) = p.2 := funext fun _ ↦ by simp

@[fun_prop] theorem continuous_fiberCoords : Continuous (fiberCoords c m) :=
  continuous_fst.comp (splitCoords c m).continuous

@[fun_prop] theorem continuous_baseCoords : Continuous (baseCoords c m) :=
  continuous_snd.comp (splitCoords c m).continuous

theorem analyticAt_fiberCoords (v : Fin (c + m) → ℂ) : AnalyticAt ℂ (fiberCoords c m) v :=
  analyticAt_fst.comp_of_eq ((splitCoords c m).analyticAt v) rfl

theorem analyticAt_baseCoords (v : Fin (c + m) → ℂ) : AnalyticAt ℂ (baseCoords c m) v :=
  analyticAt_snd.comp_of_eq ((splitCoords c m).analyticAt v) rfl
end SplitAPI
@[simp] theorem image_baseCoords_preimage_zero {N : ℕ} (Z : Set (Fin N → ℂ)) :
    baseCoords 0 N '' (baseCoords 0 N ⁻¹' Z) = Z :=
  image_preimage_eq Z fun u ↦ ⟨(splitCoords 0 N).symm (0, u), by simp⟩

/-- Open cylinder over `B ⊆ Fin m → ℂ` with fiber polydisc centered at `w₀` of radii `R`. -/
def weierstrassCylinder (c m : ℕ) (B : Set (Fin m → ℂ)) (w₀ : Fin c → ℂ) (R : Fin c → ℝ) :
    Set (Fin (c + m) → ℂ) :=
  {v | baseCoords c m v ∈ B ∧ ∀ q, fiberCoords c m v q ∈ ball (w₀ q) (R q)}

@[simp] theorem mem_weierstrassCylinder {c m : ℕ} {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ}
    {R : Fin c → ℝ} {v : Fin (c + m) → ℂ} : v ∈ weierstrassCylinder c m B w₀ R ↔
      baseCoords c m v ∈ B ∧ ∀ q, fiberCoords c m v q ∈ ball (w₀ q) (R q) := by rfl

theorem isOpen_weierstrassCylinder {c m : ℕ} {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ}
    {R : Fin c → ℝ} (hB : IsOpen B) : IsOpen (weierstrassCylinder c m B w₀ R) := by
  rw [show weierstrassCylinder c m B w₀ R =
      baseCoords c m ⁻¹' B ∩ ⋂ q, (fun v ↦ fiberCoords c m v q) ⁻¹' ball (w₀ q) (R q) by
    ext; simp [weierstrassCylinder]]
  exact (hB.preimage (continuous_baseCoords c m)).inter (isOpen_iInter_of_finite fun q ↦
    isOpen_ball.preimage ((continuous_apply q).comp (continuous_fiberCoords c m)))

/-- Ambient `ℂ`-linear equivalence lifting `L_base` identically across the first `c` fibers. -/
noncomputable def liftBaseEquiv (c m' : ℕ) (L_base : (Fin (1 + m') → ℂ) ≃L[ℂ] (Fin (m' + 1) → ℂ)) :
    (Fin ((c + 1) + m') → ℂ) ≃L[ℂ] (Fin (c + (m' + 1)) → ℂ) :=
  (splitCoords (c + 1) m').trans <| ((splitCoords c 1).prodCongr (.refl ℂ _)).trans <|
    (LinearEquiv.prodAssoc ℂ (Fin c → ℂ) (Fin 1 → ℂ) (Fin m' → ℂ)).toContinuousLinearEquiv.trans <|
      ((ContinuousLinearEquiv.refl ℂ _).prodCongr
        ((splitCoords 1 m').symm.trans L_base)).trans (splitCoords c (m' + 1)).symm
section LiftBaseAPI
variable (c m' : ℕ) (L_base : (Fin (1 + m') → ℂ) ≃L[ℂ] (Fin (m' + 1) → ℂ))
@[simp] theorem fiberCoords_liftBaseEquiv (y : Fin ((c + 1) + m') → ℂ) :
    fiberCoords c (m' + 1) (liftBaseEquiv c m' L_base y) =
      fiberCoords c 1 (fiberCoords (c + 1) m' y) := by simp [liftBaseEquiv]

@[simp] theorem baseCoords_liftBaseEquiv (y : Fin ((c + 1) + m') → ℂ) :
    baseCoords c (m' + 1) (liftBaseEquiv c m' L_base y) = L_base ((splitCoords 1 m').symm
      (baseCoords c 1 (fiberCoords (c + 1) m' y), baseCoords (c + 1) m' y)) := by
  simp [liftBaseEquiv]

theorem fiberCoords_liftBaseEquiv_symm_castAdd (v : Fin (c + (m' + 1)) → ℂ) (q : Fin c) :
    fiberCoords (c + 1) m' ((liftBaseEquiv c m' L_base).symm v) (Fin.castAdd 1 q) =
      fiberCoords c (m' + 1) v q := by
  change fiberCoords c 1 (fiberCoords (c + 1) m' ((liftBaseEquiv c m' L_base).symm v)) q = _
  simp [liftBaseEquiv]; rfl

theorem fiberCoords_liftBaseEquiv_symm_natAdd (v : Fin (c + (m' + 1)) → ℂ) (j : Fin 1) :
    fiberCoords (c + 1) m' ((liftBaseEquiv c m' L_base).symm v) (Fin.natAdd c j) =
      fiberCoords 1 m' (L_base.symm (baseCoords c (m' + 1) v)) j := by
  change baseCoords c 1 (fiberCoords (c + 1) m' ((liftBaseEquiv c m' L_base).symm v)) j = _
  simp [liftBaseEquiv]; rfl

@[simp] theorem baseCoords_liftBaseEquiv_symm (v : Fin (c + (m' + 1)) → ℂ) :
    baseCoords (c + 1) m' ((liftBaseEquiv c m' L_base).symm v) =
      baseCoords 1 m' (L_base.symm (baseCoords c (m' + 1) v)) := by simp [liftBaseEquiv]; rfl
end LiftBaseAPI

/-! ### 2. `IsWeierstrassBounded` and topological properness -/
/-- Complex-analytic subset of `weierstrassCylinder c m B w₀ R` with monic half-radius fiber
polynomials over `B`. -/
structure IsWeierstrassBounded (c m : ℕ) (Z : Set (Fin (c + m) → ℂ)) (B : Set (Fin m → ℂ))
    (w₀ : Fin c → ℂ) (R : Fin c → ℝ) : Prop where
  isOpen_base : IsOpen B
  radius_pos : ∀ q, 0 < R q
  isComplexAnalyticSetIn : IsComplexAnalyticSetIn Z (weierstrassCylinder c m B w₀ R)
  exists_monic : ∀ q : Fin c, ∃ (d : ℕ) (_ : 0 < d) (a : Fin d → (Fin m → ℂ) → ℂ),
    (∀ k, AnalyticOnNhd ℂ (a k) B) ∧
    (∀ u ∈ B, ∀ w, (monicOfCoeff fun k ↦ a k u).eval w = 0 → w ∈ closedBall (w₀ q) (R q / 2)) ∧
    ∀ v ∈ Z, (monicOfCoeff fun k ↦ a k (baseCoords c m v)).eval (fiberCoords c m v q) = 0
section BoundedAPI
variable {c m : ℕ} {Z : Set (Fin (c + m) → ℂ)} {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ}
  {R : Fin c → ℝ}
theorem IsWeierstrassBounded.subset_weierstrassCylinder (hZ : IsWeierstrassBounded c m Z B w₀ R) :
    Z ⊆ weierstrassCylinder c m B w₀ R := (isComplexAnalyticSetIn_iff.1 hZ.isComplexAnalyticSetIn).1

theorem IsWeierstrassBounded.baseCoords_mem (hZ : IsWeierstrassBounded c m Z B w₀ R) {v}
    (hv : v ∈ Z) : baseCoords c m v ∈ B := (hZ.subset_weierstrassCylinder hv).1

theorem IsWeierstrassBounded.fiberCoords_mem_closedBall (hZ : IsWeierstrassBounded c m Z B w₀ R)
    {v} (hv : v ∈ Z) (q : Fin c) : fiberCoords c m v q ∈ closedBall (w₀ q) (R q / 2) :=
  let ⟨_, _, _, _, hroot, hvan⟩ := hZ.exists_monic q
  hroot _ (hZ.baseCoords_mem hv) _ (hvan v hv)

theorem isWeierstrassBounded_empty (hB : IsOpen B) (hR : ∀ q, 0 < R q) :
    IsWeierstrassBounded c m ∅ B w₀ R :=
  ⟨hB, hR, isComplexAnalyticSetIn_empty _, fun q ↦ ⟨1, Nat.zero_lt_one, fun _ _ ↦ -w₀ q,
    fun _ _ _ ↦ analyticAt_const, fun _ _ w hw ↦ (by simpa [eval_monicOfCoeff,
      add_neg_eq_zero] using hw : w = w₀ q) ▸ mem_closedBall_self (half_pos (hR q)).le,
    fun _ ↦ False.elim⟩⟩

theorem isWeierstrassBounded_zero {N : ℕ} {Z U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hZ : IsComplexAnalyticSetIn Z U) :
    IsWeierstrassBounded 0 N (baseCoords 0 N ⁻¹' Z) U Fin.elim0 Fin.elim0 :=
  ⟨hU, fun q ↦ q.elim0, isComplexAnalyticSetIn_iff.2
    ⟨fun _ hv ↦ ⟨(isComplexAnalyticSetIn_iff.1 hZ).1 hv, fun q ↦ q.elim0⟩, fun v hv ↦
      ((isComplexAnalyticSetIn_iff.1 hZ).2 _ hv.1).preimage (analyticAt_baseCoords 0 N v)⟩,
    fun q ↦ q.elim0⟩

theorem IsWeierstrassBounded.mono_base {B' : Set (Fin m → ℂ)}
    (hZ : IsWeierstrassBounded c m Z B w₀ R) (hB' : IsOpen B') (hsub : B' ⊆ B) :
    IsWeierstrassBounded c m (Z ∩ {v | baseCoords c m v ∈ B'}) B' w₀ R :=
  ⟨hB', hZ.radius_pos, by
    have hcyl : weierstrassCylinder c m B w₀ R ∩ {v | baseCoords c m v ∈ B'} =
        weierstrassCylinder c m B' w₀ R := by
      ext; simp only [mem_inter_iff, mem_weierstrassCylinder, mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hf⟩, hb'⟩ ↦ ⟨hb', hf⟩, fun ⟨hb', hf⟩ ↦ ⟨⟨hsub hb', hf⟩, hb'⟩⟩
    exact hcyl ▸ hZ.isComplexAnalyticSetIn.inter_open (hB'.preimage (continuous_baseCoords c m)),
    fun q ↦ let ⟨d, hd, a, ha, hr, hv⟩ := hZ.exists_monic q
      ⟨d, hd, a, fun k ↦ (ha k).mono hsub, fun u hu ↦ hr u (hsub hu), fun v h ↦ hv v h.1⟩⟩

theorem IsWeierstrassBounded.inter_eq_zero_base (hZ : IsWeierstrassBounded c m Z B w₀ R)
    {Δ : (Fin m → ℂ) → ℂ} (hΔ : AnalyticOnNhd ℂ Δ B) :
    IsWeierstrassBounded c m (Z ∩ {v | Δ (baseCoords c m v) = 0}) B w₀ R :=
  ⟨hZ.isOpen_base, hZ.radius_pos, isComplexAnalyticSetIn_iff.2
    ⟨inter_subset_left.trans hZ.subset_weierstrassCylinder, fun v hv ↦
      ((isComplexAnalyticSetIn_iff.1 hZ.isComplexAnalyticSetIn).2 v hv).inter
        (PaperLib.Geometry.Complex.Analytic.AnalyticAt.complexAnalyticAt_setOf_eq_zero
          ((hΔ _ hv.1).comp_of_eq (analyticAt_baseCoords c m v) rfl))⟩,
    fun q ↦ let ⟨d, hd, a, ha, hr, hv⟩ := hZ.exists_monic q
      ⟨d, hd, a, ha, hr, fun v h ↦ hv v h.1⟩⟩

theorem IsWeierstrassBounded.isClosedIn_image_baseCoords (hZ : IsWeierstrassBounded c m Z B w₀ R) :
    closure (baseCoords c m '' Z) ∩ B = baseCoords c m '' Z := by
  refine Subset.antisymm (fun u ⟨hucl, huB⟩ ↦ ?_)
    (subset_inter subset_closure (image_subset_iff.2 fun v hv ↦ hZ.baseCoords_mem hv))
  by_contra huZ
  have hΩ : IsOpen ((splitCoords c m).symm ⁻¹' (weierstrassCylinder c m B w₀ R \ Z)) :=
    (hZ.isComplexAnalyticSetIn.isOpen_sdiff (isOpen_weierstrassCylinder hZ.isOpen_base)).preimage
      (splitCoords c m).symm.continuous
  obtain ⟨U_fib, V_base, _, hV_open, hKU, huV, hUV⟩ := generalized_tube_lemma
    (isCompact_univ_pi fun q ↦ isCompact_closedBall (w₀ q) (R q / 2)) isCompact_singleton hΩ
    fun ⟨w, u'⟩ ⟨hw, (h : u' = u)⟩ ↦ ⟨⟨by simp [h, huB], fun q ↦ by
      simpa using closedBall_subset_ball (half_lt_self (hZ.radius_pos q)) (hw q trivial)⟩,
      fun hvZ ↦ huZ ⟨_, hvZ, by simp [h]⟩⟩
  obtain ⟨_, hV, z, hzZ, rfl⟩ := mem_closure_iff.1 hucl V_base hV_open (huV (mem_singleton u))
  exact (hUV (mk_mem_prod (hKU fun q _ ↦ hZ.fiberCoords_mem_closedBall hzZ q) hV)).2
    (by simpa only [← splitCoords_apply, ContinuousLinearEquiv.symm_apply_apply] using hzZ)

theorem IsWeierstrassBounded.finite_fiber (hZ : IsWeierstrassBounded c m Z B w₀ R)
    (u : Fin m → ℂ) : {w : Fin c → ℂ | (splitCoords c m).symm (w, u) ∈ Z}.Finite := by
  choose d _ a _ _ hvan using hZ.exists_monic
  refine (Finite.pi' fun q ↦ ((monicOfCoeff fun k ↦ a q k u).roots.toFinset).finite_toSet).subset
    fun w hw q ↦ Multiset.mem_toFinset.2 ((mem_roots (monic_monicOfCoeff _).ne_zero).2 ?_)
  simpa using hvan q ((splitCoords c m).symm (w, u)) hw
end BoundedAPI

/-! ### 3. Multiset Cartesian product `piRoots` and parametric contour integrals -/
/-- Multiset Cartesian product of `c` multisets in `ℂ`, counted with product multiplicity. -/
def piRoots : ∀ {c : ℕ}, (Fin c → Multiset ℂ) → Multiset (Fin c → ℂ)
  | 0, _ => {0}
  | _ + 1, m => (m 0).bind fun t ↦ (piRoots (m ∘ Fin.succ)).map (Fin.cons t)

@[simp] theorem piRoots_zero (m : Fin 0 → Multiset ℂ) : piRoots m = {0} := by rfl

@[simp] theorem piRoots_succ {c : ℕ} (m : Fin (c + 1) → Multiset ℂ) :
    piRoots m = (m 0).bind fun t ↦ (piRoots (m ∘ Fin.succ)).map (Fin.cons t) := by rfl

@[simp] theorem mem_piRoots_iff {c : ℕ} {m : Fin c → Multiset ℂ} {α : Fin c → ℂ} :
    α ∈ piRoots m ↔ ∀ q, α q ∈ m q := by
  induction c with
  | zero => simp [Subsingleton.elim α 0]
  | succ c ih =>
    simp only [piRoots_succ, Multiset.mem_bind, Multiset.mem_map, ih, Fin.forall_fin_succ]
    exact ⟨fun ⟨_, ht, _, hβ, h⟩ ↦ h ▸ ⟨ht, hβ⟩, fun h ↦ ⟨_, h.1, _, h.2, Fin.cons_self_tail α⟩⟩

@[simp] theorem card_piRoots {c : ℕ} (m : Fin c → Multiset ℂ) :
    (piRoots m).card = ∏ q, (m q).card := by
  induction c with
  | zero => simp
  | succ c ih => rw [piRoots_succ, Multiset.card_bind, Fin.prod_univ_succ]; simp [comp_def, ih]

private theorem analyticAt_derivative_eval_monicOfCoeff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {d : ℕ} {a : Fin d → V → ℂ} {v₀ : V} (ha : ∀ k, AnalyticAt ℂ (a k) v₀)
    (ζ₀ : ℂ) : AnalyticAt ℂ
      (fun q : V × ℂ ↦ (monicOfCoeff fun k ↦ a k q.1).derivative.eval q.2) (v₀, ζ₀) := by
  have hpoly (c : Fin d → ℂ) : monicOfCoeff c = X ^ d + ∑ k : Fin d, C (c k) * X ^ (k : ℕ) :=
    Polynomial.funext fun z ↦ by simp [eval_monicOfCoeff, eval_finsetSum]
  rw [show (fun q : V × ℂ ↦ (monicOfCoeff fun k ↦ a k q.1).derivative.eval q.2) = fun q ↦
      (d : ℂ) * q.2 ^ (d - 1) + ∑ k : Fin d, a k q.1 * ((k : ℂ) * q.2 ^ ((k : ℕ) - 1)) by
    funext q; rw [hpoly, derivative_add, derivative_X_pow, derivative_sum]
    simp [eval_finsetSum, derivative_X_pow]]
  exact (analyticAt_const.mul (analyticAt_snd.pow _)).add (Finset.univ.analyticAt_fun_sum fun k _ ↦
    ((ha k).comp_of_eq analyticAt_fst rfl).mul (analyticAt_const.mul (analyticAt_snd.pow _)))

private theorem analyticAt_sum_map_roots_filter {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {d : ℕ} {a : Fin d → V → ℂ} {w : ℂ} {r : ℝ}
    (hr : 0 < r) {v₀ : V} {g : V × ℂ → ℂ}
    (ha : ∀ k, AnalyticAt ℂ (a k) v₀)
    (hsphere : ∀ ζ ∈ sphere w r, (monicOfCoeff fun k ↦ a k v₀).eval ζ ≠ 0)
    (hg : ∀ ζ ∈ closedBall w r, AnalyticAt ℂ g (v₀, ζ)) :
    AnalyticAt ℂ (fun v ↦ ((@Multiset.filter ℂ (· ∈ ball w r) (Classical.decPred _)
      (monicOfCoeff fun k ↦ a k v).roots).map fun ζ ↦ g (v, ζ)).sum) v₀ := by
  classical
  let P (v : V) : ℂ[X] := monicOfCoeff fun k ↦ a k v
  have hP_eval (ζ : ℂ) : AnalyticAt ℂ (fun q : V × ℂ ↦ (P q.1).eval q.2) (v₀, ζ) :=
    (analyticAt_eval_monicOfCoeff ((fun k ↦ a k v₀), ζ)).comp_of_eq
      (((AnalyticAt.pi ha).comp_of_eq (analyticAt_fst (𝕜 := ℂ)) rfl).prod
        (analyticAt_snd (𝕜 := ℂ))) rfl
  have hF_an : ∀ ζ ∈ sphere w |r|, AnalyticAt ℂ
      (fun q : V × ℂ ↦ g q * ((P q.1).derivative.eval q.2 / (P q.1).eval q.2)) (v₀, ζ) := by
    intro ζ hζ; rw [abs_of_pos hr] at hζ; exact (hg ζ (sphere_subset_closedBall hζ)).fun_mul
      ((analyticAt_derivative_eval_monicOfCoeff ha ζ).fun_div (hP_eval ζ) (hsphere ζ hζ))
  refine ((analyticAt_const (v := (2 * π * I)⁻¹)).fun_mul
    (analyticAt_circleIntegral hF_an)).congr ?_
  filter_upwards [(isCompact_closedBall w r).eventually_forall_of_forall_eventually
      (P := fun v ζ ↦ AnalyticAt ℂ g (v, ζ)) fun ζ hζ ↦ (hg ζ hζ).eventually_analyticAt,
    (isCompact_sphere w r).eventually_forall_of_forall_eventually
      (P := fun v ζ ↦ (P v).eval ζ ≠ 0) fun ζ hζ ↦
        (hP_eval ζ).continuousAt.eventually_ne (hsphere ζ hζ)] with v hgv hPv
  have hci := Polynomial.circleIntegral_mul_derivative_div_eval (P v) hr
    (DifferentiableOn.diffContOnCl (show DifferentiableOn ℂ (fun ζ ↦ g (v, ζ)) _ from fun ζ hζ ↦
      (hgv ζ (closure_ball w hr.ne' ▸ hζ)).curry_right.differentiableAt.differentiableWithinAt))
    fun z hz hzs ↦ hPv z hzs ((mem_roots (monic_monicOfCoeff _).ne_zero).1 hz)
  change (2 * ↑π * I)⁻¹ * ∮ ζ in C(w, r), g (v, ζ) * ((P v).derivative.eval ζ / (P v).eval ζ) = _
  rw [hci, inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- Analyticity of sums over filtered multiset root products `piRoots`. -/
theorem analyticAt_sum_map_piRoots_filter {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {c : ℕ} {d : Fin c → ℕ} {a : ∀ q, Fin (d q) → V → ℂ}
    {w : Fin c → ℂ} {r : Fin c → ℝ}
    (hr : ∀ q, 0 < r q) {v₀ : V} {G : V × (Fin c → ℂ) → ℂ} (ha : ∀ q k, AnalyticAt ℂ (a q k) v₀)
    (hsphere : ∀ q, ∀ ζ ∈ sphere (w q) (r q), (monicOfCoeff fun k ↦ a q k v₀).eval ζ ≠ 0)
    (hG : ∀ α ∈ univ.pi (fun q ↦ closedBall (w q) (r q)), AnalyticAt ℂ G (v₀, α)) :
    AnalyticAt ℂ (fun v ↦ ((piRoots fun q ↦ @Multiset.filter ℂ (· ∈ ball (w q) (r q))
      (Classical.decPred _) (monicOfCoeff fun k ↦ a q k v).roots).map
        fun α ↦ G (v, α)).sum) v₀ := by
  classical
  induction c generalizing V with
  | zero =>
    simpa only [piRoots_zero, Multiset.map_singleton, Multiset.sum_singleton, comp_def, id_eq] using
      (hG 0 fun q _ ↦ q.elim0).comp_of_eq
        ((analyticAt_id (𝕜 := ℂ) (E := V)).prod (analyticAt_const (v := (0 : Fin 0 → ℂ)))) rfl
  | succ c ih =>
    let H (p : V × ℂ) : ℂ := ((piRoots fun i : Fin c ↦
      ((monicOfCoeff fun k ↦ a i.succ k p.1).roots).filter
        (· ∈ ball (w i.succ) (r i.succ))).map fun β ↦ G (p.1, Fin.cons p.2 β)).sum
    have hH : ∀ t₀ ∈ closedBall (w 0) (r 0), AnalyticAt ℂ H (v₀, t₀) := fun t₀ ht₀ ↦
      ih (V := V × ℂ) (d := fun i ↦ d i.succ) (a := fun i k p ↦ a i.succ k p.1)
        (w := fun i ↦ w i.succ) (r := fun i ↦ r i.succ) (v₀ := (v₀, t₀))
        (G := fun x : (V × ℂ) × (Fin c → ℂ) ↦ G (x.1.1, Fin.cons x.1.2 x.2)) (fun i ↦ hr i.succ)
        (fun i k ↦ (ha i.succ k).comp_of_eq (analyticAt_fst (𝕜 := ℂ)) rfl)
        (fun i ↦ hsphere i.succ) fun β hβ ↦
          (hG (Fin.cons t₀ β) fun q _ ↦ Fin.cases ht₀ (fun i ↦ hβ i trivial) q).comp_of_eq
            (((analyticAt_fst (𝕜 := ℂ)).comp_of_eq (analyticAt_fst (𝕜 := ℂ)) rfl).prod <|
              AnalyticAt.pi fun q ↦ Fin.cases
                ((analyticAt_snd (𝕜 := ℂ)).comp_of_eq (analyticAt_fst (𝕜 := ℂ)) rfl)
                (fun i ↦ ((proj (R := ℂ) (φ := fun _ : Fin c ↦ ℂ) i).analyticAt _).comp_of_eq
                  (analyticAt_snd (𝕜 := ℂ)) rfl) q) rfl
    exact (analyticAt_sum_map_roots_filter (hr 0) (ha 0) (hsphere 0) hH).congr (.of_forall fun _ ↦
      by simp [H, piRoots_succ, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, comp_def])
section PiRootsCorollaries
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {c : ℕ}
  {d : Fin c → ℕ} {a : ∀ q, Fin (d q) → V → ℂ} {w : Fin c → ℂ} {r : Fin c → ℝ}
include V
theorem analyticAt_esymm_map_piRoots_filter (hr : ∀ q, 0 < r q) {v₀ : V}
    {G : V × (Fin c → ℂ) → ℂ} (ha : ∀ q k, AnalyticAt ℂ (a q k) v₀)
    (hsphere : ∀ q, ∀ ζ ∈ sphere (w q) (r q), (monicOfCoeff fun k ↦ a q k v₀).eval ζ ≠ 0)
    (hG : ∀ α ∈ univ.pi (fun q ↦ closedBall (w q) (r q)), AnalyticAt ℂ G (v₀, α)) (k : ℕ) :
    AnalyticAt ℂ (fun v ↦ ((piRoots fun q ↦ @Multiset.filter ℂ (· ∈ ball (w q) (r q))
      (Classical.decPred _) (monicOfCoeff fun k ↦ a q k v).roots).map
        fun α ↦ G (v, α)).esymm k) v₀ := by
  classical
  exact analyticAt_esymm_of_forall_analyticAt_sum_map_pow k fun j _ _ ↦ by
    simpa only [Multiset.map_map, comp_def] using
      analyticAt_sum_map_piRoots_filter hr ha hsphere fun α hα ↦ (hG α hα).fun_pow j

theorem eventually_card_piRoots_filter_eq (hr : ∀ q, 0 < r q) {v₀ : V}
    (ha : ∀ q k, AnalyticAt ℂ (a q k) v₀)
    (hsphere : ∀ q, ∀ ζ ∈ sphere (w q) (r q), (monicOfCoeff fun k ↦ a q k v₀).eval ζ ≠ 0) :
    ∀ᶠ v in 𝓝 v₀,
      (piRoots fun q ↦ @Multiset.filter ℂ (· ∈ ball (w q) (r q))
        (Classical.decPred _) (monicOfCoeff fun k ↦ a q k v).roots).card =
      (piRoots fun q ↦ @Multiset.filter ℂ (· ∈ ball (w q) (r q))
        (Classical.decPred _) (monicOfCoeff fun k ↦ a q k v₀).roots).card := by
  classical
  let M (v : V) :=
    piRoots fun q ↦ ((monicOfCoeff fun k ↦ a q k v).roots).filter (· ∈ ball (w q) (r q))
  have han : AnalyticAt ℂ (fun v ↦ ((M v).card : ℂ)) v₀ := by
    simpa [M] using analyticAt_sum_map_piRoots_filter hr ha hsphere
      (G := fun _ ↦ (1 : ℂ)) fun _ _ ↦ analyticAt_const
  have hcont : ContinuousAt (fun v ↦ ((M v).card : ℝ)) v₀ := by
    simpa only [comp_def, Complex.natCast_re] using
      Complex.continuous_re.continuousAt.comp han.continuousAt
  filter_upwards [hcont.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)] with v hv
  rw [mem_preimage, mem_ball, Real.dist_eq] at hv
  have hlt : |((M v).card : ℤ) - (M v₀).card| < 1 := by exact_mod_cast hv
  change (M v).card = (M v₀).card; rw [abs_lt] at hlt; omega

theorem analyticAt_prod_map_piRoots_filter (hr : ∀ q, 0 < r q) {v₀ : V}
    {G : V × (Fin c → ℂ) → ℂ} (ha : ∀ q k, AnalyticAt ℂ (a q k) v₀)
    (hsphere : ∀ q, ∀ ζ ∈ sphere (w q) (r q), (monicOfCoeff fun k ↦ a q k v₀).eval ζ ≠ 0)
    (hG : ∀ α ∈ univ.pi (fun q ↦ closedBall (w q) (r q)), AnalyticAt ℂ G (v₀, α)) :
    AnalyticAt ℂ (fun v ↦ ((piRoots fun q ↦ @Multiset.filter ℂ (· ∈ ball (w q) (r q))
      (Classical.decPred _) (monicOfCoeff fun k ↦ a q k v).roots).map
        fun α ↦ G (v, α)).prod) v₀ := by
  classical
  let M (v : V) :=
    piRoots fun q ↦ ((monicOfCoeff fun k ↦ a q k v).roots).filter (· ∈ ball (w q) (r q))
  refine (analyticAt_esymm_map_piRoots_filter hr ha hsphere hG (M v₀).card).congr ?_
  filter_upwards [eventually_card_piRoots_filter_eq hr ha hsphere] with v hcard
  let s := (M v).map fun α ↦ G (v, α)
  have hs : s.card = (M v₀).card := (Multiset.card_map _ _).trans hcard
  change s.esymm (M v₀).card = s.prod; rw [← hs]; simp [Multiset.esymm]
end PiRootsCorollaries

/-! ### 4. Proper Remmert projection in the bounded Weierstrass case -/
private theorem poly_eq_zero_iff_forall_eval_fin {P : ℂ[X]} {D : ℕ} (hdeg : P.natDegree ≤ D) :
    P = 0 ↔ ∀ m : Fin (D + 1), P.eval (m : ℂ) = 0 := by
  refine ⟨fun h _ ↦ by simp [h], eq_zero_of_degree_lt_of_eval_index_eq_zero (s := Finset.univ)
    (v := fun m : Fin (D + 1) ↦ (m : ℂ)) (fun a _ b _ hab ↦ Fin.ext (Nat.cast_injective hab)) ?_
    ∘ fun h m _ ↦ h m⟩
  rw [Finset.card_univ, Fintype.card_fin]
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le hdeg))

/-- Bounded Weierstrass Remmert projection: `baseCoords c m '' Z` is complex-analytic in `B`. -/
theorem IsWeierstrassBounded.isComplexAnalyticSetIn_image_baseCoords
    {c m : ℕ} {Z : Set (Fin (c + m) → ℂ)} {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ} {R : Fin c → ℝ}
    (hZ : IsWeierstrassBounded c m Z B w₀ R) : IsComplexAnalyticSetIn (baseCoords c m '' Z) B := by
  classical
  refine isComplexAnalyticSetIn_iff_closure_inter_eq_and_forall_mem.2
    ⟨hZ.isClosedIn_image_baseCoords, fun u₀ ⟨v₀, hv₀Z, hv₀_eq⟩ ↦ ?_⟩
  subst hv₀_eq; have hu₀B : baseCoords c m v₀ ∈ B := hZ.baseCoords_mem hv₀Z
  set u₀ := baseCoords c m v₀; choose d _ a ha_an ha_root ha_van using hZ.exists_monic
  let P (q : Fin c) (u : Fin m → ℂ) : ℂ[X] := monicOfCoeff fun k ↦ a q k u
  let T (q : Fin c) : Finset ℂ := (P q u₀).roots.toFinset
  let B_tup : Finset (Fin c → ℂ) := Fintype.piFinset T
  have hloc_Z (β : B_tup) : ∃ (ε : ℝ) (_ : 0 < ε) (n : ℕ)
      (f : Fin n → ((Fin c → ℂ) × (Fin m → ℂ)) → ℂ),
      (∀ i, AnalyticOnNhd ℂ (f i) (ball β.1 ε ×ˢ ball u₀ ε)) ∧
      ((splitCoords c m).symm ⁻¹' Z) ∩ (ball β.1 ε ×ˢ ball u₀ ε) =
        {y | ∀ i, f i y = 0} ∩ (ball β.1 ε ×ˢ ball u₀ ε) := by
    have hp_cyl : (splitCoords c m).symm (β.1, u₀) ∈ weierstrassCylinder c m B w₀ R :=
      ⟨by simp [hu₀B], fun q ↦ by
        simp only [fiberCoords_apply, splitCoords_symm_castAdd]
        exact closedBall_subset_ball (half_lt_self (hZ.radius_pos q)) (ha_root q u₀ hu₀B _ <|
          (mem_roots (monic_monicOfCoeff _).ne_zero).1 <|
            Multiset.mem_toFinset.1 (Fintype.mem_piFinset.1 β.2 q))⟩
    obtain ⟨W, hW_open, hβW, n, f, hf_an, hW_eq⟩ :=
      (((isComplexAnalyticSetIn_iff.1 hZ.isComplexAnalyticSetIn).2 _ hp_cyl).preimage
        ((splitCoords c m).symm.analyticAt _)).exists_isOpen
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW_open (β.1, u₀) hβW
    rw [← ball_prod_same] at hball
    exact ⟨ε, hε, n, f, fun i ↦ (hf_an i).mono hball,
      by rw [← inter_eq_self_of_subset_right hball, ← inter_assoc, hW_eq, inter_assoc]⟩
  choose ε_β hε_β n_β f_β hf_β hZ_β using hloc_Z
  obtain ⟨r, hr, hr_ε, hr_sep⟩ : ∃ r > 0, (∀ β : B_tup, r < ε_β β) ∧
      ∀ q, ∀ z ∈ T q, ∀ z' ∈ T q, z ≠ z' → 2 * r < dist z z' :=
    (eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds <|
      (eventually_all.2 fun β ↦ eventually_lt_nhds (hε_β β)).and <|
        eventually_all.2 fun q ↦ (eventually_all_finset (T q)).2 fun z _ ↦
          (eventually_all_finset (T q)).2 fun z' _ ↦ eventually_imp_distrib_left.2 fun hne ↦
            (eventually_lt_nhds (half_pos (dist_pos.2 hne))).mono fun _ _ ↦ by linarith).exists
      (f := 𝓝[>] 0)
  have hsphere (β : B_tup) (q : Fin c) (ζ : ℂ) (hζ : ζ ∈ sphere (β.1 q) r)
      (h0 : (P q u₀).eval ζ = 0) : False := by
    have hζT : ζ ∈ T q := Multiset.mem_toFinset.2 ((mem_roots (monic_monicOfCoeff _).ne_zero).2 h0)
    rw [mem_sphere] at hζ; rcases eq_or_ne ζ (β.1 q) with rfl | hne
    · rw [dist_self] at hζ; linarith
    · linarith [hr_sep q ζ hζT (β.1 q) (Fintype.mem_piFinset.1 β.2 q) hne]
  have hroot_loc : ∀ᶠ u in 𝓝 u₀, ∀ q w, (P q u).eval w = 0 → ∃ z ∈ T q, w ∈ ball z r := by
    have hcomp (q : Fin c) : ∀ᶠ u in 𝓝 u₀,
        ∀ ζ ∈ closedBall (w₀ q) (R q / 2) \ ⋃ z ∈ T q, ball z r, (P q u).eval ζ ≠ 0 :=
      ((isCompact_closedBall _ _).diff
        (isOpen_biUnion fun _ _ ↦ isOpen_ball)).eventually_forall_of_forall_eventually fun ζ hζ ↦
        ((analyticAt_eval_monicOfCoeff ((fun k ↦ a q k u₀), ζ)).comp_of_eq
          (((AnalyticAt.pi fun k ↦ ha_an q k u₀ hu₀B).comp_of_eq (analyticAt_fst (𝕜 := ℂ))
            rfl).prod (analyticAt_snd (𝕜 := ℂ))) rfl).continuousAt.eventually_ne fun h0 ↦
          hζ.2 <| mem_iUnion₂.2 ⟨ζ, Multiset.mem_toFinset.2
            ((mem_roots (monic_monicOfCoeff _).ne_zero).2 h0), mem_ball_self hr⟩
    filter_upwards [hZ.isOpen_base.mem_nhds hu₀B, eventually_all.2 hcomp] with u huB hu_ne q w hw
    by_contra! hnot; exact hu_ne q w ⟨ha_root q u huB w hw, by simpa using hnot⟩ hw
  let M (β : B_tup) (u : Fin m → ℂ) := piRoots fun q ↦ ((P q u).roots).filter (· ∈ ball (β.1 q) r)
  let S (β : B_tup) : Set (Fin m → ℂ) := {u | ∃ α ∈ M β u, ∀ i, f_β β i (α, u) = 0}
  have hgerm : (baseCoords c m '' Z) =ᶠ[𝓝 u₀] ⋃ β : B_tup, S β := by
    filter_upwards [hroot_loc, eventually_all.2 fun β ↦ ball_mem_nhds u₀ (hε_β β)] with u hloc hεu
    simp only [mem_image, mem_iUnion, S, mem_ofPred_eq]
    refine ⟨fun ⟨v, hvZ, hv_eq⟩ ↦ ?_, fun ⟨β, α, hαM, hf0⟩ ↦ ?_⟩
    · subst hv_eq; choose β hβT hβball using fun q ↦ hloc q (fiberCoords c m v q) (ha_van q v hvZ)
      let β' : B_tup := ⟨β, Fintype.mem_piFinset.2 hβT⟩
      have hmem : (fiberCoords c m v, baseCoords c m v) ∈
          ((splitCoords c m).symm ⁻¹' Z) ∩ (ball β'.1 (ε_β β') ×ˢ ball u₀ (ε_β β')) :=
        ⟨by simpa only [mem_preimage, ← splitCoords_apply, ContinuousLinearEquiv.symm_apply_apply]
            using hvZ,
          (dist_pi_lt_iff (hε_β β')).2 fun q ↦ (mem_ball.1 (hβball q)).trans (hr_ε β'), hεu β'⟩
      exact ⟨β', fiberCoords c m v, mem_piRoots_iff.2 fun q ↦ Multiset.mem_filter.2
        ⟨(mem_roots (monic_monicOfCoeff _).ne_zero).2 (ha_van q v hvZ), hβball q⟩,
        (hZ_β β' ▸ hmem).1⟩
    · have hmem : (α, u) ∈ {y | ∀ i, f_β β i y = 0} ∩ (ball β.1 (ε_β β) ×ˢ ball u₀ (ε_β β)) :=
        ⟨hf0, (dist_pi_lt_iff (hε_β β)).2 fun q ↦
          (mem_ball.1 (Multiset.mem_filter.1 (mem_piRoots_iff.1 hαM q)).2).trans (hr_ε β), hεu β⟩
      exact ⟨(splitCoords c m).symm (α, u), ((hZ_β β).symm ▸ hmem).1, by simp⟩
  refine (ComplexAnalyticAt.iUnion fun β ↦ ?_).congr hgerm.symm
  let D := (M β u₀).card * n_β β
  let G (m_idx : Fin (D + 1)) (p : (Fin m → ℂ) × (Fin c → ℂ)) : ℂ :=
    ∑ i : Fin (n_β β), f_β β i (p.2, p.1) * (m_idx : ℂ) ^ (i : ℕ)
  let Φ (m_idx : Fin (D + 1)) (u : Fin m → ℂ) : ℂ := ((M β u).map fun α ↦ G m_idx (u, α)).prod
  refine complexAnalyticAt_iff_eventuallyEq_setOf_eq_zero.2 ⟨D + 1, Φ, fun m_idx ↦
    analyticAt_prod_map_piRoots_filter (fun _ ↦ hr) (fun q k ↦ ha_an q k u₀ hu₀B) (hsphere β)
      fun α hα ↦ Finset.univ.analyticAt_fun_sum fun i _ ↦
        ((hf_β β i (α, u₀) ⟨(dist_pi_lt_iff (hε_β β)).2 fun q ↦
            (mem_closedBall.1 (hα q trivial)).trans_lt (hr_ε β),
          mem_ball_self (hε_β β)⟩).comp_of_eq
          ((analyticAt_snd (𝕜 := ℂ)).prod (analyticAt_fst (𝕜 := ℂ))) rfl).mul analyticAt_const, ?_⟩
  filter_upwards [eventually_card_piRoots_filter_eq (fun _ ↦ hr) (fun q k ↦ ha_an q k u₀ hu₀B)
    (hsphere β)] with u hcard
  simp only [S, mem_ofPred_eq]
  let Q (α : Fin c → ℂ) : ℂ[X] := ∑ i : Fin (n_β β), C (f_β β i (α, u)) * X ^ (i : ℕ)
  have hQ_zero (α : Fin c → ℂ) : (∀ i, f_β β i (α, u) = 0) ↔ Q α = 0 :=
    ⟨fun h ↦ by simp [Q, h], fun h i ↦ by
      simpa [Q, coeff_C_mul, coeff_X_pow, Fin.val_inj] using congrArg (·.coeff (i : ℕ)) h⟩
  have hdeg : (((M β u).map Q).prod).natDegree ≤ D := by
    refine (natDegree_multiset_prod_le _).trans ?_; rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ (n_β β) ?_).trans_eq ?_
    · intro _ hp; obtain ⟨α, _, rfl⟩ := Multiset.mem_map.1 hp; exact (natDegree_sum_le _ _).trans
        (Finset.sup_le fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans i.2.le)
    · rw [Multiset.card_map, smul_eq_mul]; dsimp only [D, M, P]; rw [hcard]
  have heval_eq (m_idx : Fin (D + 1)) : (((M β u).map Q).prod).eval (m_idx : ℂ) = Φ m_idx u := by
    rw [eval_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ by simp [Q, G, eval_finsetSum])
  simp_rw [hQ_zero, ← heval_eq, ← poly_eq_zero_iff_forall_eval_fin hdeg, Multiset.prod_eq_zero_iff,
    Multiset.mem_map]

/-! ### 5. General-position Weierstrass dimension-reduction step -/
private noncomputable def prodSwapSplitEquiv (m' : ℕ) :
    ((Fin m' → ℂ) × ℂ) ≃L[ℂ] (Fin (1 + m') → ℂ) :=
  (ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.snd ℂ _ ℂ).prod
      (ContinuousLinearMap.fst ℂ _ ℂ))
    ((ContinuousLinearMap.snd ℂ _ _).prod ((proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℂ _ _)))
    (fun ⟨_, _⟩ ↦ rfl)
    (fun ⟨_, _⟩ ↦ Prod.ext (funext fun j ↦ by rw [Fin.eq_zero j]; rfl) rfl)).trans
    (splitCoords 1 m').symm

private theorem cylinder_liftBaseEquiv_eq {c m' : ℕ} {B : Set (Fin (m' + 1) → ℂ)}
    {w₀ : Fin c → ℂ} {R : Fin c → ℝ} {L_base : (Fin (1 + m') → ℂ) ≃L[ℂ] (Fin (m' + 1) → ℂ)}
    {B' : Set (Fin m' → ℂ)} {t₀ : ℂ} {r₀ : ℝ}
    (hU : L_base '' weierstrassCylinder 1 m' B' (fun _ ↦ t₀) (fun _ ↦ r₀) ⊆ B) :
    (liftBaseEquiv c m' L_base) '' weierstrassCylinder (c + 1) m' B' (Fin.addCases w₀ fun _ ↦ t₀)
        (Fin.addCases R fun _ ↦ r₀) =
      {v ∈ weierstrassCylinder c (m' + 1) B w₀ R | baseCoords c (m' + 1) v ∈
        L_base '' weierstrassCylinder 1 m' B' (fun _ ↦ t₀) (fun _ ↦ r₀)} := by
  ext v; refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hyB', hyf⟩, rfl⟩
    have hbase : baseCoords c (m' + 1) (liftBaseEquiv c m' L_base y) ∈
        L_base '' weierstrassCylinder 1 m' B' (fun _ ↦ t₀) (fun _ ↦ r₀) := by
      rw [baseCoords_liftBaseEquiv]; exact mem_image_of_mem L_base ⟨by simpa using hyB', fun j ↦ by
        simpa only [fiberCoords_splitCoords_symm, baseCoords_apply, Fin.addCases_right] using
          hyf (Fin.natAdd c j)⟩
    refine ⟨⟨hU hbase, fun q ↦ ?_⟩, hbase⟩; rw [fiberCoords_liftBaseEquiv]
    simpa only [fiberCoords_apply, Fin.addCases_left] using hyf (Fin.castAdd 1 q)
  · rintro ⟨⟨_, hvf⟩, ⟨q, ⟨hqB', hqt⟩, hLq⟩⟩
    have hq_eq : L_base.symm (baseCoords c (m' + 1) v) = q := by rw [← hLq, L_base.symm_apply_apply]
    refine ⟨(liftBaseEquiv c m' L_base).symm v, ⟨by simpa [hq_eq] using hqB', fun k ↦ ?_⟩,
      (liftBaseEquiv c m' L_base).apply_symm_apply v⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [fiberCoords_liftBaseEquiv_symm_castAdd, Fin.addCases_left]; exact hvf i
    · simp only [fiberCoords_liftBaseEquiv_symm_natAdd, hq_eq, Fin.addCases_right]; exact hqt j

/-- Weierstrass dimension-reduction step at `u₀ ∈ B \ interior (baseCoords c (m' + 1) '' Z)`. -/
theorem IsWeierstrassBounded.exists_step_of_notMem_interior
    {c m' : ℕ} {Z : Set (Fin (c + (m' + 1)) → ℂ)} {B : Set (Fin (m' + 1) → ℂ)}
    {w₀ : Fin c → ℂ} {R : Fin c → ℝ} {u₀ : Fin (m' + 1) → ℂ}
    (hZ : IsWeierstrassBounded c (m' + 1) Z B w₀ R) (hu₀ : u₀ ∈ B)
    (hnot : u₀ ∉ interior (baseCoords c (m' + 1) '' Z)) :
    ∃ (L_base : (Fin (1 + m') → ℂ) ≃L[ℂ] (Fin (m' + 1) → ℂ)) (U₀ : Set (Fin (m' + 1) → ℂ))
      (B' : Set (Fin m' → ℂ)) (w₀' : Fin (c + 1) → ℂ) (R' : Fin (c + 1) → ℝ),
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ B ∧
      (liftBaseEquiv c m' L_base) '' weierstrassCylinder (c + 1) m' B' w₀' R' =
        {v ∈ weierstrassCylinder c (m' + 1) B w₀ R | baseCoords c (m' + 1) v ∈ U₀} ∧
      IsWeierstrassBounded (c + 1) m'
        ((liftBaseEquiv c m' L_base) ⁻¹' {v ∈ Z | baseCoords c (m' + 1) v ∈ U₀}) B' w₀' R' := by
  classical
  let B_img := baseCoords c (m' + 1) '' Z
  have hB_img : IsComplexAnalyticSetIn B_img B := hZ.isComplexAnalyticSetIn_image_baseCoords
  let e_swap : (Fin (1 + m') → ℂ) ≃L[ℂ] (Fin (m' + 1) → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i ↦ proj (finCongr (Nat.add_comm m' 1) i))
    (ContinuousLinearMap.pi fun j ↦ proj (finCongr (Nat.add_comm 1 m') j))
    (fun _ ↦ by ext; simp) (fun _ ↦ by ext; simp)
  by_cases hu₀_img : u₀ ∈ B_img
  · obtain ⟨W₀, hW₀, hu₀W, _, g_fam, hg_an, hB_img_eq⟩ :=
      ((isComplexAnalyticSetIn_iff.1 hB_img).2 u₀ hu₀).exists_isOpen
    have hmem_iff {u : Fin (m' + 1) → ℂ} (huW : u ∈ W₀) : u ∈ B_img ↔ ∀ j, g_fam j u = 0 := by
      simpa [huW] using Set.ext_iff.1 hB_img_eq u
    obtain ⟨j₀, hgj₀_nz⟩ : ∃ j, ¬ (g_fam j =ᶠ[𝓝 u₀] 0) := by
      by_contra! hall; refine hnot (mem_interior_iff_mem_nhds.2 ?_)
      filter_upwards [hW₀.mem_nhds hu₀W, eventually_all.2 hall] with u hu h; exact (hmem_iff hu).2 h
    set g := g_fam j₀; let e₀ := (prodSwapSplitEquiv m').trans e_swap
    obtain ⟨L_prod, ⟨x₀, t₀⟩, hL_pt, hord_ne⟩ :=
      ((hg_an j₀ u₀ hu₀W).comp_of_eq (e₀.analyticAt _)
        (e₀.apply_symm_apply u₀)).exists_continuousLinearEquiv_analyticOrderAt_ne_top fun h ↦
        hgj₀_nz ((h.comp_tendsto e₀.symm.continuousAt.tendsto).mono fun _ hu ↦ by
          simpa [comp_def] using hu)
    let L_base := (prodSwapSplitEquiv m').symm.trans (L_prod.trans e₀)
    let φ := (prodSwapSplitEquiv m').trans L_base
    have hφ_eq (x : Fin m' → ℂ) (t : ℂ) : φ (x, t) = e₀ (L_prod (x, t)) := by simp [φ, L_base]
    have hL_u₀ : φ (x₀, t₀) = u₀ := by rw [hφ_eq, hL_pt, e₀.apply_symm_apply]
    let F₀ : (Fin m' → ℂ) × ℂ → ℂ := g ∘ φ
    have hF_an : AnalyticAt ℂ F₀ (x₀, t₀) := (hg_an j₀ u₀ hu₀W).comp_of_eq (φ.analyticAt _) hL_u₀
    have hord_F : analyticOrderAt (fun t ↦ F₀ (x₀, t)) t₀ ≠ ⊤ := by
      simpa only [F₀, Function.comp_apply, hφ_eq] using hord_ne
    obtain ⟨d₀, hd₀_eq⟩ := ENat.ne_top_iff_exists.1 hord_F
    have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero fun h0 ↦
      (hF_an.curry_right.analyticOrderAt_eq_zero.1 (by simp [← hd₀_eq, h0]))
        (by simpa [F₀, hL_u₀] using (hmem_iff hu₀W).1 hu₀_img j₀)
    obtain ⟨c₀, uF, hc₀_an, hc₀_zero, hu_an, hu_ne, hF_fac⟩ :=
      hF_an.exists_weierstrassPreparation hd₀_eq.symm
    let P₀ (x : Fin m' → ℂ) : ℂ[X] := (monicOfCoeff fun i ↦ c₀ i x).comp (X - C t₀)
    have hP_monic (x : Fin m' → ℂ) : (P₀ x).Monic :=
      (monic_monicOfCoeff _).comp (monic_X_sub_C t₀) (by simp)
    have hP_deg (x : Fin m' → ℂ) : (P₀ x).natDegree = d₀ := by simp [P₀, natDegree_comp]
    let a₀ (k : Fin d₀) (x : Fin m' → ℂ) : ℂ := (P₀ x).coeff (k : ℕ)
    have ha₀_eq (x : Fin m' → ℂ) : monicOfCoeff (fun k ↦ a₀ k x) = P₀ x :=
      monicOfCoeff_coeff (hP_monic x) (hP_deg x)
    have ha₀_an (k : Fin d₀) : AnalyticAt ℂ (a₀ k) x₀ :=
      (analyticAt_linearMap_monicOfCoeff
        { toFun := fun p ↦ (p.comp (X - C t₀)).coeff (k : ℕ)
          map_add' := fun _ _ ↦ by simp [add_comp]
          map_smul' := fun _ _ ↦ by simp [smul_comp] } _).comp_of_eq (AnalyticAt.pi hc₀_an) rfl
    have hnhd_xt : ∀ᶠ p : (Fin m' → ℂ) × ℂ in 𝓝 (x₀, t₀),
        φ p ∈ W₀ ∩ B ∧ F₀ p = (P₀ p.1).eval p.2 * uF p ∧ uF p ≠ 0 := by
      filter_upwards [φ.continuous.continuousAt.preimage_mem_nhds
        (hL_u₀.symm ▸ (hW₀.inter hZ.isOpen_base).mem_nhds ⟨hu₀W, hu₀⟩), hF_fac,
        hu_an.continuousAt.eventually_ne hu_ne] with p hpW hpF hpu
      exact ⟨hpW, by simpa [P₀, eval_comp] using hpF, hpu⟩
    obtain ⟨r₀, hr₀, hball_xt⟩ := Metric.mem_nhds_iff.1 hnhd_xt
    have hroots_ev : ∀ᶠ x in 𝓝 x₀, ∀ w ∈ (P₀ x).roots, w ∈ ball t₀ (r₀ / 2) := by
      let γ (x : Fin m' → ℂ) : Sym ℂ d₀ := (Sym.coeffHomeomorph ℂ d₀).symm fun k ↦ a₀ k x
      have hγ (x : Fin m' → ℂ) (z : ℂ) : z ∈ γ x ↔ z ∈ (P₀ x).roots := by
        dsimp only [γ]
        rw [← Sym.mem_coe, Sym.coeffHomeomorph_symm_apply, Sym.coeffEquiv_symm_apply, ha₀_eq]
      have hx₀_mem : γ x₀ ∈ {s : Sym ℂ d₀ | ∀ z ∈ s, z ∈ ball t₀ (r₀ / 2)} := fun w hw ↦ by
        have heval := (mem_roots (hP_monic x₀).ne_zero).1 ((hγ x₀ w).1 hw)
        have hwt : w = t₀ := sub_eq_zero.1 <| (pow_eq_zero_iff hd₀_pos.ne').1 <| by
          simpa [P₀, eval_comp, eval_monicOfCoeff, hc₀_zero] using heval
        exact hwt ▸ mem_ball_self (half_pos hr₀)
      filter_upwards [((Sym.coeffHomeomorph ℂ d₀).symm.continuous.continuousAt.comp
        (AnalyticAt.pi ha₀_an).continuousAt).preimage_mem_nhds
        ((Sym.isOpen_setOf_forall_mem (n := d₀) isOpen_ball).mem_nhds hx₀_mem)] with x hx w hw
      exact hx w ((hγ x w).2 hw)
    obtain ⟨δ₁, hδ₁, hball_x⟩ := Metric.mem_nhds_iff.1
      (hroots_ev.and (eventually_all.2 fun k ↦ (ha₀_an k).eventually_analyticAt))
    let B' := ball x₀ (min δ₁ r₀)
    let U₀ := L_base '' weierstrassCylinder 1 m' B' (fun _ ↦ t₀) (fun _ ↦ r₀)
    have hU₀_open : IsOpen U₀ :=
      L_base.toHomeomorph.isOpenMap _ (isOpen_weierstrassCylinder isOpen_ball)
    have hu₀_mem : u₀ ∈ U₀ := ⟨prodSwapSplitEquiv m' (x₀, t₀), ⟨by
      simp [B', prodSwapSplitEquiv, hδ₁, hr₀], fun _ ↦ by simp [prodSwapSplitEquiv, hr₀]⟩, hL_u₀⟩
    have hxt_mem {x} {t} (hx : x ∈ B') (ht : t ∈ ball t₀ r₀) : (x, t) ∈ ball (x₀, t₀) r₀ :=
      ball_prod_same x₀ t₀ r₀ ▸ ⟨ball_subset_ball (min_le_right _ _) hx, ht⟩
    have hU₀_W₀ : U₀ ⊆ W₀ ∩ B := by
      rintro _ ⟨q, ⟨hqx, hqt⟩, rfl⟩
      have hq_eq : prodSwapSplitEquiv m' (baseCoords 1 m' q, fiberCoords 1 m' q 0) = q := by
        ext k; refine Fin.addCases (fun j ↦ ?_) (fun _ ↦ by simp [prodSwapSplitEquiv]) k
        rw [Fin.eq_zero j]; simp [prodSwapSplitEquiv]
      exact hq_eq ▸ (hball_xt (hxt_mem hqx (hqt 0))).1
    have hU₀_B : U₀ ⊆ B := fun _ hu ↦ (hU₀_W₀ hu).2
    let w₀' : Fin (c + 1) → ℂ := Fin.addCases w₀ fun _ ↦ t₀
    let R' : Fin (c + 1) → ℝ := Fin.addCases R fun _ ↦ r₀
    have hcyl_eq := cylinder_liftBaseEquiv_eq (c := c) (w₀ := w₀) (R := R) hU₀_B
    refine ⟨L_base, U₀, B', w₀', R', hU₀_open, hu₀_mem, hU₀_B, hcyl_eq, ?_⟩
    let L := liftBaseEquiv c m' L_base
    let Z' := L ⁻¹' {v ∈ Z | baseCoords c (m' + 1) v ∈ U₀}
    have hZ_an : IsComplexAnalyticSetIn Z' (weierstrassCylinder (c + 1) m' B' w₀' R') :=
      isComplexAnalyticSetIn_iff.2 ⟨fun y hy ↦ by
        have hLy : L y ∈ {v ∈ weierstrassCylinder c (m' + 1) B w₀ R |
            baseCoords c (m' + 1) v ∈ U₀} := ⟨hZ.subset_weierstrassCylinder hy.1, hy.2⟩
        rw [← hcyl_eq, mem_image] at hLy; obtain ⟨y', hy', hy_eq⟩ := hLy
        exact L.injective hy_eq ▸ hy', fun y hy ↦ by
        have hLy := mem_image_of_mem L hy; rw [hcyl_eq] at hLy
        exact ((isComplexAnalyticSetIn_iff.1 (hZ.isComplexAnalyticSetIn.inter_open
          (hU₀_open.preimage (continuous_baseCoords c (m' + 1))))).2 (L y) hLy).preimage
          (L.analyticAt y)⟩
    have hbase_amb (y : Fin ((c + 1) + m') → ℂ) : baseCoords c (m' + 1) (L y) =
        φ (baseCoords (c + 1) m' y, fiberCoords (c + 1) m' y (Fin.natAdd c 0)) :=
      (baseCoords_liftBaseEquiv c m' L_base y).trans <| congrArg (L_base ∘ (splitCoords 1 m').symm)
        (Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; rfl) rfl)
    have hPt0_of_mem {y : Fin ((c + 1) + m') → ℂ} (hy : y ∈ Z') :
        (P₀ (baseCoords (c + 1) m' y)).eval (fiberCoords (c + 1) m' y (Fin.natAdd c 0)) = 0 := by
      have hy_cyl := (isComplexAnalyticSetIn_iff.1 hZ_an).1 hy
      have hg0 : F₀ (baseCoords (c + 1) m' y, fiberCoords (c + 1) m' y (Fin.natAdd c 0)) = 0 := by
        dsimp only [F₀, Function.comp_apply, g]; rw [← hbase_amb y]
        exact (hmem_iff (hU₀_W₀ hy.2).1).1 ⟨L y, hy.1, rfl⟩ j₀
      obtain ⟨_, hfac_xt, hu_xt⟩ :=
        hball_xt (hxt_mem hy_cyl.1 (by simpa [w₀', R'] using hy_cyl.2 (Fin.natAdd c 0)))
      exact (mul_eq_zero.1 (hfac_xt.symm.trans hg0)).resolve_right hu_xt
    refine ⟨isOpen_ball, fun q' ↦ Fin.addCases (fun q ↦ by simp [R', hZ.radius_pos q])
      (fun _ ↦ by simp [R', hr₀]) q', hZ_an, fun q' ↦ Fin.addCases (fun q ↦ ?_) (fun j ↦ ?_) q'⟩
    · obtain ⟨d_q, hd_q, a_q, ha_q_an, ha_q_root, ha_q_van⟩ := hZ.exists_monic q
      let P_q (u : Fin (m' + 1) → ℂ) : ℂ[X] := monicOfCoeff fun k ↦ a_q k u
      let M_t (x : Fin m' → ℂ) := ((P₀ x).roots).filter (· ∈ ball t₀ (3 * r₀ / 4))
      have hM_eq {x : Fin m' → ℂ} (hx : x ∈ B') : M_t x = (P₀ x).roots :=
        Multiset.filter_eq_self.2 fun w hw ↦ ball_subset_ball (by linarith)
          ((hball_x (ball_subset_ball (min_le_left _ _) hx)).1 w hw)
      let R_q (x : Fin m' → ℂ) : ℂ[X] := ((M_t x).map fun t ↦ P_q (φ (x, t))).prod
      have hM_card {x : Fin m' → ℂ} (hx : x ∈ B') : (M_t x).card = d₀ := by
        rw [hM_eq hx, ← (IsAlgClosed.splits (P₀ x)).natDegree_eq_card_roots, hP_deg]
      have hRq_deg {x : Fin m' → ℂ} (hx : x ∈ B') : (R_q x).natDegree = d₀ * d_q := by
        rw [natDegree_multiset_prod_of_monic _ fun p hp ↦ by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.1 hp; exact monic_monicOfCoeff _, Multiset.map_map]
        simp [P_q, natDegree_monicOfCoeff, hM_card hx]
      let D_q := d₀ * d_q
      let b_q (k : Fin D_q) (x : Fin m' → ℂ) : ℂ := (R_q x).coeff (k : ℕ)
      have hb_eq {x : Fin m' → ℂ} (hx : x ∈ B') : monicOfCoeff (fun k ↦ b_q k x) = R_q x :=
        monicOfCoeff_coeff (monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_monicOfCoeff _)
          (hRq_deg hx)
      have heval_an (w : ℂ) : AnalyticOnNhd ℂ (fun x ↦ (R_q x).eval w) B' := fun x₁ hx₁ ↦ by
        have hx_δ₁ : x₁ ∈ ball x₀ δ₁ := ball_subset_ball (min_le_left _ _) hx₁
        have hsphere_pt : ∀ ζ ∈ sphere t₀ (3 * r₀ / 4),
            (monicOfCoeff fun k ↦ a₀ k x₁).eval ζ ≠ 0 := fun ζ hζ h0 ↦ by
          have hmem := (hball_x hx_δ₁).1 ζ ((mem_roots (hP_monic x₁).ne_zero).2 (ha₀_eq x₁ ▸ h0))
          rw [mem_ball] at hmem; rw [mem_sphere] at hζ; linarith
        have hg_1d : ∀ ζ ∈ closedBall t₀ (3 * r₀ / 4),
            AnalyticAt ℂ (fun p : (Fin m' → ℂ) × ℂ ↦ (P_q (φ p)).eval w) (x₁, ζ) := fun ζ hζ ↦ by
          have hpt_U₀ : φ (x₁, ζ) ∈ U₀ := mem_image_of_mem L_base ⟨by simpa [prodSwapSplitEquiv]
            using hx₁, fun _ ↦ by
              simpa [prodSwapSplitEquiv] using (mem_closedBall.1 hζ).trans_lt (by linarith)⟩
          exact (analyticAt_eval_monicOfCoeff _).comp_of_eq
            (((AnalyticAt.pi fun k ↦ (ha_q_an k _ (hU₀_B hpt_U₀)).comp_of_eq (φ.analyticAt _)
              rfl)).prod (analyticAt_const (v := w))) rfl
        refine (analyticAt_esymm_of_forall_analyticAt_sum_map_pow
          (m := fun x ↦ (M_t x).map fun t ↦ (P_q (φ (x, t))).eval w) (x₀ := x₁) d₀ fun j _ _ ↦ by
            simpa only [M_t, ha₀_eq, Multiset.map_map, comp_def] using
              analyticAt_sum_map_roots_filter (by linarith) (fun k ↦ (hball_x hx_δ₁).2 k)
                hsphere_pt fun ζ hζ ↦ (hg_1d ζ hζ).fun_pow j).congr ?_
        filter_upwards [isOpen_ball.mem_nhds hx₁] with x hx
        let s := (M_t x).map fun t ↦ (P_q (φ (x, t))).eval w
        have hs : s.card = d₀ := (Multiset.card_map _ _).trans (hM_card hx)
        rw [eval_multiset_prod, Multiset.map_map]
        change s.esymm d₀ = s.prod; rw [← hs]; simp [Multiset.esymm]
      have hb_an (k : Fin D_q) : AnalyticOnNhd ℂ (b_q k) B' := by
        let nodes : Fin (D_q + 1) → ℂ := fun m_idx ↦ (m_idx : ℂ)
        refine AnalyticOnNhd.congr isOpen_ball (fun x hx ↦ Finset.univ.analyticAt_fun_sum
          fun m_idx _ ↦ (heval_an (nodes m_idx) x hx).mul
            (analyticAt_const (v := (Lagrange.basis Finset.univ nodes m_idx).coeff (k : ℕ))))
          fun x hx ↦ ?_
        have hdeg_lt : (R_q x).degree < (Finset.univ : Finset (Fin (D_q + 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (hRq_deg hx ▸ D_q.lt_succ_self))
        symm; conv_lhs =>
          change (lcoeff ℂ (k : ℕ)) (R_q x)
          rw [Lagrange.eq_interpolate (v := nodes) (fun a _ b _ h ↦ Fin.ext (Nat.cast_injective h))
            hdeg_lt, Lagrange.interpolate_apply, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [lcoeff_apply, coeff_C_mul]
      refine ⟨D_q, Nat.mul_pos hd₀_pos hd_q, b_q, hb_an, fun x hx w hw ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hb_eq hx, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hw
        obtain ⟨_, hv, hwt0⟩ := Multiset.mem_map.1 hw; obtain ⟨t, htM, rfl⟩ := Multiset.mem_map.1 hv
        have ht_r₀ : t ∈ ball t₀ r₀ := ball_subset_ball (by linarith) (Multiset.mem_filter.1 htM).2
        have hφ_B : φ (x, t) ∈ B := hU₀_B (mem_image_of_mem L_base ⟨by
          simpa [prodSwapSplitEquiv] using hx, fun _ ↦ by simpa [prodSwapSplitEquiv] using ht_r₀⟩)
        simpa [w₀', R'] using ha_q_root _ hφ_B w hwt0
      · have hxB' : baseCoords (c + 1) m' y ∈ B' := ((isComplexAnalyticSetIn_iff.1 hZ_an).1 hy).1
        set x := baseCoords (c + 1) m' y; set t := fiberCoords (c + 1) m' y (Fin.natAdd c 0)
        have hfib_eq : fiberCoords (c + 1) m' y (Fin.castAdd 1 q) =
            fiberCoords c (m' + 1) (L y) q := by
          simpa only [fiberCoords_apply] using congrFun (fiberCoords_liftBaseEquiv _ _ _ y).symm q
        rw [hb_eq hxB', eval_multiset_prod, Multiset.prod_eq_zero_iff]
        refine Multiset.mem_map.2 ⟨P_q (φ (x, t)), Multiset.mem_map.2
          ⟨t, (hM_eq hxB').symm ▸ (mem_roots (hP_monic x).ne_zero).2 (hPt0_of_mem hy), rfl⟩, ?_⟩
        rw [← hbase_amb y, hfib_eq]; exact ha_q_van (L y) hy.1
    · rw [Fin.eq_zero j]; refine ⟨d₀, hd₀_pos, a₀,
        fun k x hx ↦ (hball_x (ball_subset_ball (min_le_left _ _) hx)).2 k,
        fun x hx w hw ↦ ?_, fun y hy ↦ by rw [ha₀_eq]; exact hPt0_of_mem hy⟩
      simpa [w₀', R'] using ball_subset_closedBall ((hball_x (ball_subset_ball (min_le_left _ _)
        hx)).1 w ((mem_roots (hP_monic x).ne_zero).2 (ha₀_eq x ▸ hw)))
  · let q₀ := e_swap.symm u₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((hB_img.isOpen_sdiff hZ.isOpen_base).preimage
      e_swap.continuous) q₀ (by simpa [q₀] using ⟨hu₀, hu₀_img⟩)
    let B' := ball (baseCoords 1 m' q₀) ε
    let U₀ := e_swap '' weierstrassCylinder 1 m' B' (fun _ ↦ fiberCoords 1 m' q₀ 0) (fun _ ↦ ε)
    have hU₀_V : U₀ ⊆ B \ B_img := by
      rintro _ ⟨q, ⟨hqx, hqt⟩, rfl⟩; refine hball ((dist_pi_lt_iff hε).2 fun k ↦ Fin.addCases
        (fun j ↦ Fin.eq_zero j ▸ mem_ball.1 (hqt 0))
        (fun i ↦ (dist_le_pi_dist _ _ i).trans_lt (mem_ball.1 hqx)) k)
    have hU₀_B : U₀ ⊆ B := fun _ hu ↦ (hU₀_V hu).1
    let R' : Fin (c + 1) → ℝ := Fin.addCases R fun _ ↦ ε
    have hZ_empty : {v ∈ Z | baseCoords c (m' + 1) v ∈ U₀} = ∅ :=
      eq_empty_of_forall_notMem fun v hv ↦ (hU₀_V hv.2).2 ⟨v, hv.1, rfl⟩
    refine ⟨e_swap, U₀, B', Fin.addCases w₀ fun _ ↦ fiberCoords 1 m' q₀ 0, R',
      e_swap.toHomeomorph.isOpenMap _ (isOpen_weierstrassCylinder isOpen_ball),
      ⟨q₀, ⟨mem_ball_self hε, fun j ↦ Fin.eq_zero j ▸ mem_ball_self hε⟩,
        e_swap.apply_symm_apply u₀⟩, hU₀_B, cylinder_liftBaseEquiv_eq hU₀_B, ?_⟩
    rw [hZ_empty, preimage_empty]; exact isWeierstrassBounded_empty isOpen_ball fun q' ↦
      Fin.addCases (fun q ↦ by simp [R', hZ.radius_pos q]) (fun _ ↦ by simp [R', hε]) q'
end ComplexAnalytic
