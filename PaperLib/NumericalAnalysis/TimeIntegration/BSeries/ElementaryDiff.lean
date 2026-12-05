module

public import PaperLib.NumericalAnalysis.TimeIntegration.BSeries.RootedTree
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.RingTheory.HahnSeries.Addition

import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Elementary Differentials, Tree Stumps, Formal Taylor Evaluation, and Jet Compatibility

Higher Fréchet derivative permutation symmetry over `ℝ`, Butcher elementary differentials and
`n`-stump differentials on general real normed spaces, formal power series in the step size via
`HahnSeries ℕ M`, formal multilinear Cauchy evaluation, formal Taylor evaluation over positive
integer compositions, the one-dimensional polynomial jet formula via Faà di Bruno's theorem, and
compatibility of formal Taylor evaluation with continuous multilinear map evaluation and tree
grafting.

## Main declarations

- `PaperLib.NumericalAnalysis.BSeries.iteratedFDeriv_comp_perm`,
  `PaperLib.NumericalAnalysis.BSeries.iteratedFDeriv_comp_perm_of_contDiff_infty`: permutation
  symmetry of higher Fréchet derivatives over `ℝ`.
- `PaperLib.NumericalAnalysis.BSeries.elementaryDiff`,
  `PaperLib.NumericalAnalysis.BSeries.elementaryDiff_tau`,
  `PaperLib.NumericalAnalysis.BSeries.elementaryDiff_graft_ofFn`,
  `PaperLib.NumericalAnalysis.BSeries.contDiff_elementaryDiff`: recursive elementary differentials
  `𝐅_f(t) : E → E` on unlabelled rooted trees and their `C^∞` smoothness.
- `PaperLib.NumericalAnalysis.BSeries.treeStump`, `PaperLib.NumericalAnalysis.BSeries.stumpDiff`,
  `PaperLib.NumericalAnalysis.BSeries.stumpDiff_tau`,
  `PaperLib.NumericalAnalysis.BSeries.stumpDiff_zero_apply`,
  `PaperLib.NumericalAnalysis.BSeries.stumpDiff_graft_ofFn`,
  `PaperLib.NumericalAnalysis.BSeries.stumpDiff_apply_elementaryDiff`: `n`-stump grafting `t *^n`
  and continuous `n`-multilinear stump differentials `𝐅_f(t *^n)(y₀) : E [×n]→L[ℝ] E`.
- `PaperLib.NumericalAnalysis.BSeries.ofCoeff`, `PaperLib.NumericalAnalysis.BSeries.constSeries`,
  `PaperLib.NumericalAnalysis.BSeries.hPowSMul`,
  `PaperLib.NumericalAnalysis.BSeries.formalMultilinearEval`,
  `PaperLib.NumericalAnalysis.BSeries.posCompositions`,
  `PaperLib.NumericalAnalysis.BSeries.formalTaylorEval`: formal series in step size
  `HahnSeries ℕ M`, degree shifts, formal multilinear Cauchy evaluation, positive integer
  compositions, and formal Taylor evaluation.
- `PaperLib.NumericalAnalysis.BSeries.jetPoly`,
  `PaperLib.NumericalAnalysis.BSeries.coeff_formalTaylorEval_eq_iteratedDeriv`,
  `PaperLib.NumericalAnalysis.BSeries.coeff_formalTaylorEval_eq_iteratedDeriv_self`,
  `PaperLib.NumericalAnalysis.BSeries.formalTaylorEval_clm_apply`,
  `PaperLib.NumericalAnalysis.BSeries.formalTaylorEval_multilinear_apply`,
  `PaperLib.NumericalAnalysis.BSeries.formalTaylorEval_elementaryDiff_graft_ofFn`: polynomial jet
  formula, Leibniz compatibility for continuous linear/multilinear maps, and formal tree-grafting
  recurrence.
-/

public section
noncomputable section
open scoped ContDiff Finset

namespace PaperLib.NumericalAnalysis.BSeries

/-! ### Higher Fréchet Derivative Symmetry and Smooth Multilinear Evaluation -/

section SymmetryAndSmoothness
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Over `ℝ`, the `m`-th iterated Fréchet derivative of a `C^m` map is invariant under permuting
its direction arguments. -/
theorem iteratedFDeriv_comp_perm {f : E → F} {m : ℕ} (hf : ContDiff ℝ m f) (y₀ : E)
    (v : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    iteratedFDeriv ℝ m f y₀ (v ∘ σ) = iteratedFDeriv ℝ m f y₀ v := by
  rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf (v ∘ σ) y₀,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf v y₀,
    (σ.ofFn_comp_perm v).iteratedFDerivAlong_eq hf (by simp)]

/-- Over `ℝ`, the `m`-th iterated Fréchet derivative of a `C^∞` map is invariant under permuting
its direction arguments. -/
theorem iteratedFDeriv_comp_perm_of_contDiff_infty {f : E → F} {m : ℕ} (hf : ContDiff ℝ ∞ f)
    (y₀ : E) (v : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    iteratedFDeriv ℝ m f y₀ (v ∘ σ) = iteratedFDeriv ℝ m f y₀ v :=
  iteratedFDeriv_comp_perm (hf.of_le (by simp)) y₀ v σ

/-- Pointwise evaluation `y ↦ H y (fun i ↦ g i y)` of a `C^n` family of continuous `m`-multilinear
maps `H : E → E [×m]→L[ℝ] F` on `C^n` vector arguments `g : Fin m → E → E` is `C^n`. -/
theorem contDiff_multilinear_apply {m : ℕ} {n : ℕ∞ω} {H : E → E [×m]→L[ℝ] F} {g : Fin m → E → E}
    (hH : ContDiff ℝ n H) (hg : ∀ i, ContDiff ℝ n (g i)) :
    ContDiff ℝ n fun y ↦ H y fun i ↦ g i y := by
  induction m with
  | zero =>
    have heq : (fun y ↦ H y fun i ↦ g i y) =
        fun y ↦ continuousMultilinearCurryFin0 ℝ E F (H y) := by
      funext y; rw [continuousMultilinearCurryFin0_apply, Subsingleton.elim (fun i ↦ g i y) 0]
    rw [heq]; exact (continuousMultilinearCurryFin0 ℝ E F).contDiff.comp hH
  | succ m ih =>
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
    have hH' : ContDiff ℝ n fun y ↦ C (H y) (g 0 y) := (C.contDiff.comp hH).clm_apply (hg 0)
    have heq : (fun y ↦ H y fun i ↦ g i y) = fun y ↦ (C (H y) (g 0 y)) fun j ↦ g j.succ y := by
      funext y; change H y (fun i ↦ g i y) = H y (Fin.cons (g 0 y) fun j ↦ g j.succ y)
      congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [heq]; exact ih hH' fun j ↦ hg j.succ

end SymmetryAndSmoothness

/-! ### Elementary Differentials and Tree Stumps -/

section SymmetrizedMultisetHelper
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def symTupleEval {m : ℕ} (M : E [×m]→L[ℝ] F) (u : Fin m → E) : F :=
  (m.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin m), M (u ∘ σ)

private lemma symTupleEval_comp_perm {m : ℕ} (M : E [×m]→L[ℝ] F) (u : Fin m → E)
    (τ : Equiv.Perm (Fin m)) : symTupleEval M (u ∘ τ) = symTupleEval M u := by
  simp only [symTupleEval]; congr 1; exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl

private lemma symTupleEval_congr_arity (K : ∀ m : ℕ, E [×m]→L[ℝ] F) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (u : Fin m₂ → E) : symTupleEval (K m₁) (u ∘ finCongr hm) = symTupleEval (K m₂) u := by
  subst hm; rfl

private lemma symTupleEval_eq_of_symm {m : ℕ} (M : E [×m]→L[ℝ] F) (u : Fin m → E)
    (hsym : ∀ σ : Equiv.Perm (Fin m), M (u ∘ σ) = M u) : symTupleEval M u = M u := by
  simp only [symTupleEval, hsym, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  exact inv_smul_smul₀ hm (M u)

private lemma list_perm_exists_finEquiv {α : Type*} {L₁ L₂ : List α} (hp : L₁.Perm L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₁.get i = L₂.get (e i) := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | cons _ _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨{ toFun := Fin.cases 0 fun j ↦ (e j).succ, invFun := Fin.cases 0 fun j ↦ (e.symm j).succ
             left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
             right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i },
      fun i ↦ Fin.cases rfl (fun j ↦ he j) i⟩
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩; rcases i with ⟨_ | _ | n, hn⟩; · rfl
    · rfl
    · have hswap : (Equiv.swap (0 : Fin (l.length + 2)) 1) ⟨n + 2, hn⟩ = ⟨n + 2, hn⟩ := by
        apply Equiv.swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff]
      rw [hswap]; rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private def symMultisetEval (K : ∀ m : ℕ, E [×m]→L[ℝ] F) (s : Multiset E) : F :=
  Quotient.liftOn s (fun L : List E ↦ symTupleEval (K L.length) L.get) fun L₁ L₂ hp ↦ by
    obtain ⟨e, he⟩ := list_perm_exists_finEquiv hp
    let τ : Equiv.Perm (Fin L₁.length) := e.trans (finCongr hp.length_eq.symm)
    have hget : L₁.get = (L₂.get ∘ finCongr hp.length_eq) ∘ τ := by funext i; rw [he i]; simp [τ]
    rw [hget, symTupleEval_comp_perm, symTupleEval_congr_arity K hp.length_eq]

private lemma symMultisetEval_zero (K : ∀ m : ℕ, E [×m]→L[ℝ] F) : symMultisetEval K 0 = K 0 0 := by
  change symTupleEval (K 0) [].get = K 0 0; rw [symTupleEval_eq_of_symm]
  · congr 1; exact Subsingleton.elim _ _
  · intro σ; congr 1; exact Subsingleton.elim _ _

private lemma symMultisetEval_ofFn {m : ℕ} (K : ∀ k : ℕ, E [×k]→L[ℝ] F) (u : Fin m → E)
    (hsym : ∀ σ : Equiv.Perm (Fin m), K m (u ∘ σ) = K m u) :
    symMultisetEval K (List.ofFn u) = K m u := by
  change symTupleEval (K (List.ofFn u).length) (List.ofFn u).get = K m u
  have hlen : (List.ofFn u).length = m := List.length_ofFn
  have hget : (List.ofFn u).get = u ∘ finCongr hlen := by funext i; simp; rfl
  rw [hget, symTupleEval_congr_arity K hlen, symTupleEval_eq_of_symm (K m) u hsym]

end SymmetrizedMultisetHelper

section ElementaryDiffAndStumps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The elementary differential `𝐅_f(t) : E → E` associated with a vector field `f : E → E` and
an unlabelled rooted tree `t`, defined by well-founded recursion on `t.order` via permutation-
symmetrized evaluation of `iteratedFDeriv` on child elementary differentials. -/
def elementaryDiff (f : E → E) (t : RootedTree) (y₀ : E) : E :=
  WellFounded.fix (measure RootedTree.order).wf
    (fun u rec ↦
      symMultisetEval (fun m ↦ iteratedFDeriv ℝ m f y₀)
        (u.children.pmap (fun c hc ↦ rec c (order_lt_of_mem_children hc)) fun _ hc ↦ hc))
    t

private lemma elementaryDiff_eq_symMultisetEval (f : E → E) (t : RootedTree) (y₀ : E) :
    elementaryDiff f t y₀ =
      symMultisetEval (fun m ↦ iteratedFDeriv ℝ m f y₀)
        (t.children.map fun c ↦ elementaryDiff f c y₀) := by
  conv_lhs => rw [elementaryDiff, WellFounded.fix_eq]
  rw [Multiset.pmap_eq_map]; rfl

/-- On the single-vertex tree `tau`, the elementary differential coincides with `f`. -/
@[simp, grind =] theorem elementaryDiff_tau (f : E → E) (y₀ : E) :
    elementaryDiff f tau y₀ = f y₀ := by
  rw [elementaryDiff_eq_symMultisetEval, children_tau, Multiset.map_zero, symMultisetEval_zero,
    iteratedFDeriv_zero_apply]

/-- For `f` of class `C^∞` over `ℝ`, the elementary differential of a grafted tree
`graft (List.ofFn t)` evaluates `iteratedFDeriv ℝ m f y₀` on the child elementary differentials. -/
theorem elementaryDiff_graft_ofFn {m : ℕ} {f : E → E} (hf : ContDiff ℝ ∞ f)
    (t : Fin m → RootedTree) (y₀ : E) :
    elementaryDiff f (graft (List.ofFn t)) y₀ =
      iteratedFDeriv ℝ m f y₀ fun i ↦ elementaryDiff f (t i) y₀ := by
  rw [elementaryDiff_eq_symMultisetEval, children_graft]
  have hmap : (Multiset.ofList (List.ofFn t)).map (fun c ↦ elementaryDiff f c y₀) =
      List.ofFn fun i ↦ elementaryDiff f (t i) y₀ := by rw [Multiset.map_coe, List.map_ofFn]; rfl
  rw [hmap]
  exact symMultisetEval_ofFn (fun k ↦ iteratedFDeriv ℝ k f y₀)
    (fun i ↦ elementaryDiff f (t i) y₀) (iteratedFDeriv_comp_perm_of_contDiff_infty hf y₀ _)

/-- On a tree with a single child `u`, `elementaryDiff f (graft {u}) y₀` evaluates `fderiv ℝ f y₀`
at `elementaryDiff f u y₀`. -/
@[simp, grind =] theorem elementaryDiff_graft_singleton (f : E → E) (u : RootedTree) (y₀ : E) :
    elementaryDiff f (graft {u}) y₀ = fderiv ℝ f y₀ (elementaryDiff f u y₀) := by
  rw [elementaryDiff_eq_symMultisetEval, children_graft]
  have hmap : ({u} : Multiset RootedTree).map (fun c ↦ elementaryDiff f c y₀) =
      List.ofFn fun _ : Fin 1 ↦ elementaryDiff f u y₀ := rfl
  rw [hmap, symMultisetEval_ofFn (fun k ↦ iteratedFDeriv ℝ k f y₀)
    (fun _ : Fin 1 ↦ elementaryDiff f u y₀) (fun _ ↦ rfl), iteratedFDeriv_one_apply]

/-- For every `C^∞` vector field `f : E → E` and rooted tree `t`, the elementary differential
`elementaryDiff f t : E → E` is `C^∞`. -/
theorem contDiff_elementaryDiff {f : E → E} (hf : ContDiff ℝ ∞ f) (t : RootedTree) :
    ContDiff ℝ ∞ (elementaryDiff f t) := by
  induction t using RootedTree.induction_on with
  | step g ih =>
    obtain ⟨L, rfl⟩ : ∃ L : List RootedTree, (L : Multiset RootedTree) = g := Quot.exists_rep g
    have hL : (L : Multiset RootedTree) = List.ofFn L.get := by rw [List.ofFn_get]
    rw [hL, funext (elementaryDiff_graft_ofFn hf L.get)]
    exact contDiff_multilinear_apply (hf.iteratedFDeriv_right (by simp))
      fun i ↦ ih (L.get i) (Multiset.mem_coe.mpr (List.get_mem L i))

/-- The `n`-stump `t *^n : (Fin n → RootedTree) → RootedTree`, grafting `n` additional subtrees
`t' 0, …, t' (n - 1)` onto the root of `t` alongside `t.children`. -/
def treeStump (t : RootedTree) (n : ℕ) (t' : Fin n → RootedTree) : RootedTree :=
  graft (t.children + List.ofFn t')

/-- Definitional unfolding of `treeStump`. -/
theorem treeStump_def (t : RootedTree) (n : ℕ) (t' : Fin n → RootedTree) :
    treeStump t n t' = graft (t.children + List.ofFn t') := by rfl

@[simp, grind =] theorem treeStump_tau (n : ℕ) (t' : Fin n → RootedTree) :
    treeStump tau n t' = graft (List.ofFn t') := by rw [treeStump_def, children_tau, zero_add]

@[simp, grind =] theorem treeStump_graft (g : Multiset RootedTree) (n : ℕ)
    (t' : Fin n → RootedTree) :
    treeStump (graft g) n t' = graft (g + List.ofFn t') := by rw [treeStump_def, children_graft]

/-- The `0`-stump of any rooted tree `t` leaves `t` unchanged. -/
theorem treeStump_zero (t : RootedTree) (t' : Fin 0 → RootedTree) : treeStump t 0 t' = t := by
  rw [treeStump_def, List.ofFn_zero, Multiset.coe_nil, add_zero, graft_children]

private lemma sumElim_comp_finSumFinEquiv_symm {α : Type*} {m n : ℕ}
    (u : Fin m → α) (v : Fin n → α) :
    (fun i ↦ Sum.elim u v (finSumFinEquiv.symm i)) = Fin.append u v := by
  funext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp

private lemma iteratedFDeriv_congr_arity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (y₀ : E) {a b : ℕ} (hab : a = b) (v : Fin b → E) :
    iteratedFDeriv ℝ a f y₀ (v ∘ finCongr hab) = iteratedFDeriv ℝ b f y₀ v := by
  subst hab; rfl

private lemma list_ofFn_append {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem (by simp)
  intro k hk₁ hk₂; simp only [List.length_ofFn] at hk₁; rw [List.getElem_ofFn]
  by_cases hkm : k < m
  · rw [List.getElem_append_left (by simpa using hkm), List.getElem_ofFn]
    exact congrArg (Fin.append u v) rfl ▸ Fin.append_left u v ⟨k, hkm⟩
  · rw [List.getElem_append_right (by simpa using Nat.not_lt.mp hkm), List.getElem_ofFn]
    simp only [List.length_ofFn]
    have hnat : (⟨k, hk₁⟩ : Fin (m + n)) = Fin.natAdd m ⟨k - m, by omega⟩ := by ext; simp; omega
    rw [hnat, Fin.append_right]

/-- The stump differential `𝐅_f(t *^n)(y₀) : E [×n]→L[ℝ] E`, obtained by permutation-symmetrized
partial evaluation of `iteratedFDeriv ℝ (m + n) f y₀` on the `m` child elementary differentials of
`t`. -/
def stumpDiff (f : E → E) (t : RootedTree) (n : ℕ) (y₀ : E) : E [×n]→L[ℝ] E :=
  symMultisetEval
    (fun m ↦ ((iteratedFDeriv ℝ (m + n) f y₀).domDomCongr finSumFinEquiv.symm).currySum)
    (t.children.map fun c ↦ elementaryDiff f c y₀)

/-- On `tau`, the `n`-stump differential coincides with `iteratedFDeriv ℝ n f y₀`. -/
@[simp, grind =] theorem stumpDiff_tau (f : E → E) (n : ℕ) (y₀ : E) :
    stumpDiff f tau n y₀ = iteratedFDeriv ℝ n f y₀ := by
  rw [stumpDiff, children_tau, Multiset.map_zero, symMultisetEval_zero]; ext v
  change iteratedFDeriv ℝ (0 + n) f y₀ (fun i ↦ Sum.elim 0 v (finSumFinEquiv.symm i)) =
    iteratedFDeriv ℝ n f y₀ v
  have harg : (fun i : Fin (0 + n) ↦ Sum.elim (0 : Fin 0 → E) v (finSumFinEquiv.symm i)) =
      v ∘ finCongr (Nat.zero_add n) := by
    funext i; refine Fin.addCases (fun a ↦ Fin.elim0 a) (fun b ↦ ?_) i
    simp only [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Function.comp_apply]
    congr 1; ext; simp
  rw [harg, iteratedFDeriv_congr_arity f y₀ (Nat.zero_add n) v]

/-- Evaluating the `0`-stump differential `stumpDiff f t 0 y₀` on `v : Fin 0 → E` recovers
`elementaryDiff f t y₀`. -/
theorem stumpDiff_zero_apply (f : E → E) (t : RootedTree) (y₀ : E) (v : Fin 0 → E) :
    stumpDiff f t 0 y₀ v = elementaryDiff f t y₀ := by
  rw [stumpDiff, elementaryDiff_eq_symMultisetEval]
  generalize t.children.map (fun c ↦ elementaryDiff f c y₀) = s
  obtain ⟨L, rfl⟩ : ∃ L : List E, (L : Multiset E) = s := Quot.exists_rep s
  change (symTupleEval
    (((iteratedFDeriv ℝ (L.length + 0) f y₀).domDomCongr finSumFinEquiv.symm).currySum)
    L.get) v = symTupleEval (iteratedFDeriv ℝ L.length f y₀) L.get
  simp only [symTupleEval, smul_apply, sum_apply,
    ContinuousMultilinearMap.currySum_apply, ContinuousMultilinearMap.domDomCongr_apply]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1; funext i
  have hi : i = Fin.castAdd 0 i := by ext; rfl
  conv_lhs => rw [hi, finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- For `f` of class `C^∞` over `ℝ`, the `n`-stump differential of `graft (List.ofFn t)` evaluates
`iteratedFDeriv ℝ (m + n) f y₀` on the child elementary differentials followed by `v`. -/
theorem stumpDiff_graft_ofFn {m n : ℕ} {f : E → E} (hf : ContDiff ℝ ∞ f)
    (t : Fin m → RootedTree) (y₀ : E) (v : Fin n → E) :
    stumpDiff f (graft (List.ofFn t)) n y₀ v =
      iteratedFDeriv ℝ (m + n) f y₀ (Fin.append (fun i ↦ elementaryDiff f (t i) y₀) v) := by
  rw [stumpDiff, children_graft]; let u : Fin m → E := fun i ↦ elementaryDiff f (t i) y₀
  have hmap : (Multiset.ofList (List.ofFn t)).map (fun c ↦ elementaryDiff f c y₀) =
      List.ofFn u := by rw [Multiset.map_coe, List.map_ofFn]; rfl
  rw [hmap, symMultisetEval_ofFn]
  · change iteratedFDeriv ℝ (m + n) f y₀ (fun i ↦ Sum.elim u v (finSumFinEquiv.symm i)) = _
    rw [sumElim_comp_finSumFinEquiv_symm]
  · intro σ; ext w
    change iteratedFDeriv ℝ (m + n) f y₀ (fun i ↦ Sum.elim (u ∘ σ) w (finSumFinEquiv.symm i)) =
      iteratedFDeriv ℝ (m + n) f y₀ (fun i ↦ Sum.elim u w (finSumFinEquiv.symm i))
    let σ' : Equiv.Perm (Fin (m + n)) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin n))).trans finSumFinEquiv)
    have hcomp : (fun i ↦ Sum.elim (u ∘ σ) w (finSumFinEquiv.symm i)) =
        (fun i ↦ Sum.elim u w (finSumFinEquiv.symm i)) ∘ σ' := by
      funext i; simp only [σ', Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      rcases finSumFinEquiv.symm i with a | b <;> rfl
    rw [hcomp]; exact iteratedFDeriv_comp_perm_of_contDiff_infty hf y₀ _ σ'

/-- Evaluating the `n`-stump differential `stumpDiff f t n y₀` on `n` elementary differentials
`elementaryDiff f (t' j) y₀` yields the elementary differential of `treeStump t n t'`. -/
theorem stumpDiff_apply_elementaryDiff {n : ℕ} {f : E → E} (hf : ContDiff ℝ ∞ f)
    (t : RootedTree) (t' : Fin n → RootedTree) (y₀ : E) :
    stumpDiff f t n y₀ (fun j ↦ elementaryDiff f (t' j) y₀) =
      elementaryDiff f (treeStump t n t') y₀ := by
  rw [← graft_children t]
  obtain ⟨L, hL_eq⟩ : ∃ L : List RootedTree, (L : Multiset RootedTree) = t.children :=
    Quot.exists_rep t.children
  rw [← hL_eq, ← List.ofFn_get L, stumpDiff_graft_ofFn hf, treeStump_graft]
  have hsum : (List.ofFn L.get : Multiset RootedTree) + List.ofFn t' =
      List.ofFn (Fin.append L.get t') := by rw [list_ofFn_append, Multiset.coe_add]
  rw [hsum, elementaryDiff_graft_ofFn hf]
  congr 1; funext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

/-- For `f` of class `C^∞` over `ℝ`, the stump differential map `stumpDiff f t n` is `C^∞`. -/
theorem contDiff_stumpDiff {f : E → E} (hf : ContDiff ℝ ∞ f) (t : RootedTree) (n : ℕ) :
    ContDiff ℝ ∞ (stumpDiff f t n) := by
  rw [← graft_children t]
  obtain ⟨L, hL_eq⟩ : ∃ L : List RootedTree, (L : Multiset RootedTree) = t.children :=
    Quot.exists_rep t.children
  rw [← hL_eq, ← List.ofFn_get L]
  let T : (E [×(L.length + n)]→L[ℝ] E) ≃ₗᵢ[ℝ] E [×L.length]→L[ℝ] E [×n]→L[ℝ] E :=
    (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E E finSumFinEquiv.symm).trans
      (ContinuousMultilinearMap.currySumEquiv ℝ (Fin L.length) (Fin n) E E)
  have heq : stumpDiff f (graft (List.ofFn L.get)) n = fun y₀ ↦
      T (iteratedFDeriv ℝ (L.length + n) f y₀) (fun i ↦ elementaryDiff f (L.get i) y₀) := by
    funext y₀; ext v; rw [stumpDiff_graft_ofFn hf]
    change _ = iteratedFDeriv ℝ (L.length + n) f y₀
      (fun k ↦ Sum.elim (fun i ↦ elementaryDiff f (L.get i) y₀) v (finSumFinEquiv.symm k))
    rw [sumElim_comp_finSumFinEquiv_symm]
  rw [heq]; exact contDiff_multilinear_apply (T.contDiff.comp (hf.iteratedFDeriv_right (by simp)))
    fun i ↦ contDiff_elementaryDiff hf (L.get i)

end ElementaryDiffAndStumps

end PaperLib.NumericalAnalysis.BSeries
end
end

public section
noncomputable section
open scoped ContDiff Finset

namespace PaperLib.NumericalAnalysis.BSeries

/-! ### Formal Power Series in Step Size and Formal Evaluations -/

section FormalPowerSeries

/-- Construct a formal power series in `HahnSeries ℕ M` directly from its sequence of coefficients
`c : ℕ → M`, using well-foundedness of `ℕ`. -/
def ofCoeff {M : Type*} [Zero M] (c : ℕ → M) : HahnSeries ℕ M where
  coeff := c
  isPWO_support' := Set.IsPWO.of_linearOrder _

/-- Definitional unfolding of `ofCoeff`. -/
theorem ofCoeff_def {M : Type*} [Zero M] (c : ℕ → M) :
    ofCoeff c = ⟨c, Set.IsPWO.of_linearOrder _⟩ := by rfl

@[simp, grind =] theorem coeff_ofCoeff {M : Type*} [Zero M] (c : ℕ → M) (k : ℕ) :
    (ofCoeff c).coeff k = c k := by rfl

@[simp, grind =] theorem ofCoeff_coeff {M : Type*} [Zero M] (S : HahnSeries ℕ M) :
    ofCoeff S.coeff = S := by ext; rfl

@[simp, grind =] theorem ofCoeff_zero {M : Type*} [Zero M] :
    ofCoeff (0 : ℕ → M) = 0 := by ext; rfl

/-- Additivity of `ofCoeff` on coefficient sequences. -/
theorem ofCoeff_add {M : Type*} [AddMonoid M] (c₁ c₂ : ℕ → M) :
    ofCoeff (c₁ + c₂) = ofCoeff c₁ + ofCoeff c₂ := by ext; rfl

/-- Scalar-multiplication compatibility of `ofCoeff` on coefficient sequences. -/
theorem ofCoeff_smul {R M : Type*} [Zero M] [SMulZeroClass R M] (r : R) (c : ℕ → M) :
    ofCoeff (r • c) = r • ofCoeff c := by ext; rfl

/-- Constant formal power series `m h^0` in `HahnSeries ℕ M` with degree-`0` coefficient `m` and
vanishing positive-degree coefficients. -/
def constSeries {M : Type*} [Zero M] (m : M) : HahnSeries ℕ M := HahnSeries.single 0 m

/-- Definitional unfolding of `constSeries`. -/
theorem constSeries_def {M : Type*} [Zero M] (m : M) :
    constSeries m = HahnSeries.single 0 m := by rfl

@[simp, grind =] theorem coeff_constSeries_zero {M : Type*} [Zero M] (m : M) :
    (constSeries m).coeff 0 = m := by exact HahnSeries.coeff_single_same 0 m

/-- Every positive-degree coefficient of `constSeries m` vanishes. -/
theorem coeff_constSeries_of_ne_zero {M : Type*} [Zero M] (m : M) {k : ℕ} (hk : k ≠ 0) :
    (constSeries m).coeff k = 0 := by exact HahnSeries.coeff_single_of_ne hk

@[simp, grind =] theorem coeff_constSeries_succ {M : Type*} [Zero M] (m : M) (k : ℕ) :
    (constSeries m).coeff (k + 1) = 0 := coeff_constSeries_of_ne_zero m (Nat.succ_ne_zero k)

@[simp, grind =] theorem constSeries_zero {M : Type*} [Zero M] :
    constSeries (0 : M) = 0 := by exact HahnSeries.single_eq_zero

@[simp, grind =] theorem constSeries_add {M : Type*} [AddMonoid M] (m₁ m₂ : M) :
    constSeries (m₁ + m₂) = constSeries m₁ + constSeries m₂ := by
  exact HahnSeries.single_add 0 m₁ m₂

@[simp, grind =] theorem constSeries_smul {R M : Type*} [Zero M] [SMulZeroClass R M]
    (r : R) (m : M) : constSeries (r • m) = r • constSeries m := by
  ext k; by_cases hk : k = 0
  · subst hk; simp
  · simp [coeff_constSeries_of_ne_zero _ hk]

/-- Formal multiplication by `h^d` on `HahnSeries ℕ M`, shifting coefficients up by degree `d`. -/
def hPowSMul {M : Type*} [Zero M] (d : ℕ) (S : HahnSeries ℕ M) : HahnSeries ℕ M :=
  ofCoeff fun k ↦ if d ≤ k then S.coeff (k - d) else 0

/-- Definitional unfolding of `hPowSMul`. -/
theorem hPowSMul_def {M : Type*} [Zero M] (d : ℕ) (S : HahnSeries ℕ M) :
    hPowSMul d S = ofCoeff fun k ↦ if d ≤ k then S.coeff (k - d) else 0 := by rfl

@[simp, grind =] theorem coeff_hPowSMul {M : Type*} [Zero M] (d : ℕ) (S : HahnSeries ℕ M) (k : ℕ) :
    (hPowSMul d S).coeff k = if d ≤ k then S.coeff (k - d) else 0 := by rfl

@[simp, grind =] theorem hPowSMul_zero {M : Type*} [Zero M] (S : HahnSeries ℕ M) :
    hPowSMul 0 S = S := by ext k; simp

@[simp, grind =] theorem hPowSMul_zero_right {M : Type*} [Zero M] (d : ℕ) :
    hPowSMul d (0 : HahnSeries ℕ M) = 0 := by ext k; simp

/-- Iterated degree shifts add exponents: `hPowSMul (d₁ + d₂) S = hPowSMul d₁ (hPowSMul d₂ S)`. -/
theorem hPowSMul_add {M : Type*} [Zero M] (d₁ d₂ : ℕ) (S : HahnSeries ℕ M) :
    hPowSMul (d₁ + d₂) S = hPowSMul d₁ (hPowSMul d₂ S) := by
  ext k; simp only [coeff_hPowSMul]
  by_cases h12 : d₁ + d₂ ≤ k
  · rw [ite_eq_left h12, ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_sub]
  · rw [ite_eq_right h12]; by_cases h1 : d₁ ≤ k
    · rw [ite_eq_left h1, ite_eq_right (by omega)]
    · rw [ite_eq_right h1]

/-- Shifting a constant series `constSeries m` by `h^d` produces the monomial `single d m`. -/
theorem hPowSMul_constSeries {M : Type*} [Zero M] (d : ℕ) (m : M) :
    hPowSMul d (constSeries m) = HahnSeries.single d m := by
  ext k; rw [coeff_hPowSMul, HahnSeries.coeff_single]; by_cases hkd : k = d
  · subst hkd; simp
  · rw [ite_eq_right hkd]; by_cases hle : d ≤ k
    · rw [ite_eq_left hle, coeff_constSeries_of_ne_zero m (by omega)]
    · rw [ite_eq_right hle]

/-- Degree shift `hPowSMul d` distributes over series addition. -/
theorem hPowSMul_map_add {M : Type*} [AddMonoid M] (d : ℕ) (S₁ S₂ : HahnSeries ℕ M) :
    hPowSMul d (S₁ + S₂) = hPowSMul d S₁ + hPowSMul d S₂ := by
  ext k; simp only [coeff_hPowSMul, HahnSeries.coeff_add]; split_ifs <;> simp

/-- Degree shift `hPowSMul d` commutes with scalar multiplication. -/
theorem hPowSMul_map_smul {R M : Type*} [Zero M] [SMulZeroClass R M]
    (d : ℕ) (r : R) (S : HahnSeries ℕ M) : hPowSMul d (r • S) = r • hPowSMul d S := by
  ext k; simp only [coeff_hPowSMul, HahnSeries.coeff_smul]; split_ifs <;> simp

end FormalPowerSeries

section FormalEvaluations
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Formal multilinear Cauchy evaluation `A(X_0, …, X_{m-1})` of a formal series of continuous
`m`-multilinear maps `A : HahnSeries ℕ (E [×m]→L[ℝ] F)` on `m` formal vector series
`X : Fin m → HahnSeries ℕ E`. -/
def formalMultilinearEval {m : ℕ} (A : HahnSeries ℕ (E [×m]→L[ℝ] F))
    (X : Fin m → HahnSeries ℕ E) : HahnSeries ℕ F :=
  ofCoeff fun k ↦ ∑ d ∈ Finset.Nat.antidiagonalTuple (m + 1) k,
    (A.coeff (d 0)) fun i : Fin m ↦ (X i).coeff (d i.succ)

/-- Definitional unfolding of `formalMultilinearEval`. -/
theorem formalMultilinearEval_def {m : ℕ} (A : HahnSeries ℕ (E [×m]→L[ℝ] F))
    (X : Fin m → HahnSeries ℕ E) :
    formalMultilinearEval A X = ofCoeff fun k ↦ ∑ d ∈ Finset.Nat.antidiagonalTuple (m + 1) k,
      (A.coeff (d 0)) fun i : Fin m ↦ (X i).coeff (d i.succ) := by rfl

@[simp, grind =] theorem coeff_formalMultilinearEval {m : ℕ} (A : HahnSeries ℕ (E [×m]→L[ℝ] F))
    (X : Fin m → HahnSeries ℕ E) (k : ℕ) :
    (formalMultilinearEval A X).coeff k = ∑ d ∈ Finset.Nat.antidiagonalTuple (m + 1) k,
      (A.coeff (d 0)) fun i : Fin m ↦ (X i).coeff (d i.succ) := by rfl

@[simp, grind =] theorem formalMultilinearEval_zero_left {m : ℕ} (X : Fin m → HahnSeries ℕ E) :
    formalMultilinearEval (0 : HahnSeries ℕ (E [×m]→L[ℝ] F)) X = 0 := by ext k; simp

/-- Additivity of `formalMultilinearEval` in the operator series `A`. -/
theorem formalMultilinearEval_add_left {m : ℕ} (A₁ A₂ : HahnSeries ℕ (E [×m]→L[ℝ] F))
    (X : Fin m → HahnSeries ℕ E) :
    formalMultilinearEval (A₁ + A₂) X = formalMultilinearEval A₁ X + formalMultilinearEval A₂ X :=
  by ext k; simp [HahnSeries.coeff_add, Finset.sum_add_distrib]

/-- Real-scalar homogeneity of `formalMultilinearEval` in the operator series `A`. -/
theorem formalMultilinearEval_smul_left {m : ℕ} (c : ℝ) (A : HahnSeries ℕ (E [×m]→L[ℝ] F))
    (X : Fin m → HahnSeries ℕ E) :
    formalMultilinearEval (c • A) X = c • formalMultilinearEval A X := by
  ext k; simp [Finset.smul_sum]

/-- For `m = 0` arguments, `formalMultilinearEval A X` evaluates each coefficient `A.coeff k` on
`0 : Fin 0 → E`. -/
theorem formalMultilinearEval_zero_args (A : HahnSeries ℕ (E [×0]→L[ℝ] F))
    (X : Fin 0 → HahnSeries ℕ E) :
    formalMultilinearEval A X = ofCoeff fun k ↦ A.coeff k 0 := by
  ext k; rw [coeff_formalMultilinearEval, coeff_ofCoeff]
  change (∑ d ∈ Finset.Nat.antidiagonalTuple 1 k,
    (A.coeff (d 0)) fun i : Fin 0 ↦ (X i).coeff (d i.succ)) = A.coeff k 0
  rw [Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
  congr 1; exact Subsingleton.elim _ _

/-- The finite set of positive integer compositions of `k` into `r` strictly positive parts
`α : Fin r → ℕ` satisfying `(∀ j, 0 < α j) ∧ ∑ j, α j = k`. -/
def posCompositions (r k : ℕ) : Finset (Fin r → ℕ) :=
  (Finset.Nat.antidiagonalTuple r k).filter fun α ↦ ∀ j, 0 < α j

/-- Definitional unfolding of `posCompositions`. -/
theorem posCompositions_def (r k : ℕ) :
    posCompositions r k = (Finset.Nat.antidiagonalTuple r k).filter fun α ↦ ∀ j, 0 < α j := by rfl

@[simp, grind =] theorem mem_posCompositions {r k : ℕ} {α : Fin r → ℕ} :
    α ∈ posCompositions r k ↔ (∀ j, 0 < α j) ∧ ∑ j, α j = k := by
  simp [posCompositions, Finset.Nat.mem_antidiagonalTuple, and_comm]

@[simp, grind =] theorem posCompositions_zero_zero : posCompositions 0 0 = {0} := by
  ext α; simp [Subsingleton.elim α 0]

@[simp, grind =] theorem posCompositions_zero_succ (k : ℕ) : posCompositions 0 (k + 1) = ∅ := by
  ext α; simp

@[simp, grind =] theorem posCompositions_succ_zero (r : ℕ) : posCompositions (r + 1) 0 = ∅ := by
  ext α; simp only [mem_posCompositions, Finset.notMem_empty, iff_false, not_and]
  intro hpos hsum; have h0 := hpos 0
  have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ (0 : Fin (r + 1)))
  omega

/-- When `k < r`, there are no compositions of `k` into `r` strictly positive parts. -/
theorem posCompositions_eq_empty_of_lt {r k : ℕ} (hkr : k < r) : posCompositions r k = ∅ := by
  ext α; simp only [mem_posCompositions, Finset.notMem_empty, iff_false, not_and]; intro hpos hsum
  have hcard : r ≤ ∑ j : Fin r, α j := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ Nat.succ_le_of_lt (hpos j)
  omega

/-- Formal Taylor evaluation `G(Y) ∈ HahnSeries ℕ M` of `G : E → M` at a formal series
`Y : HahnSeries ℕ E` around `Y.coeff 0`. -/
def formalTaylorEval (G : E → M) (Y : HahnSeries ℕ E) : HahnSeries ℕ M :=
  ofCoeff fun k ↦ ∑ r ∈ Finset.range (k + 1), (r.factorial : ℝ)⁻¹ •
    ∑ α ∈ posCompositions r k, iteratedFDeriv ℝ r G (Y.coeff 0) fun j ↦ Y.coeff (α j)

/-- Definitional unfolding of `formalTaylorEval`. -/
theorem formalTaylorEval_def (G : E → M) (Y : HahnSeries ℕ E) :
    formalTaylorEval G Y = ofCoeff fun k ↦ ∑ r ∈ Finset.range (k + 1), (r.factorial : ℝ)⁻¹ •
      ∑ α ∈ posCompositions r k, iteratedFDeriv ℝ r G (Y.coeff 0) fun j ↦ Y.coeff (α j) := by rfl

/-- Degree-`k` coefficient formula for `formalTaylorEval G Y`. -/
theorem coeff_formalTaylorEval (G : E → M) (Y : HahnSeries ℕ E) (k : ℕ) :
    (formalTaylorEval G Y).coeff k = ∑ r ∈ Finset.range (k + 1), (r.factorial : ℝ)⁻¹ •
          ∑ α ∈ posCompositions r k, iteratedFDeriv ℝ r G (Y.coeff 0) fun j ↦ Y.coeff (α j) := by
  rfl

@[simp, grind =] theorem coeff_formalTaylorEval_zero (G : E → M) (Y : HahnSeries ℕ E) :
    (formalTaylorEval G Y).coeff 0 = G (Y.coeff 0) := by
  rw [coeff_formalTaylorEval]; simp [Finset.range_one, posCompositions_zero_zero]

/-- Formal Taylor evaluation on a constant series `constSeries y₀` yields `constSeries (G y₀)`. -/
@[simp, grind =] theorem formalTaylorEval_constSeries (G : E → M) (y₀ : E) :
    formalTaylorEval G (constSeries y₀) = constSeries (G y₀) := by
  ext (_ | k); · simp
  rw [coeff_formalTaylorEval, coeff_constSeries_succ]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  rcases r with _ | r; · simp
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun α hα ↦ ?_)
  have h0 : (fun j : Fin (r + 1) ↦ (constSeries y₀).coeff (α j)) 0 = 0 :=
    coeff_constSeries_of_ne_zero y₀ ((mem_posCompositions.mp hα).1 0).ne'
  exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (r + 1)) h0

/-- Formal Taylor evaluation of a constant map `fun _ ↦ m₀` produces `constSeries m₀`. -/
theorem formalTaylorEval_const (m₀ : M) (Y : HahnSeries ℕ E) :
    formalTaylorEval (fun _ : E ↦ m₀) Y = constSeries m₀ := by
  ext (_ | k); · simp
  rw [coeff_formalTaylorEval, coeff_constSeries_succ]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  rcases r with _ | r; · simp
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun α _ ↦ ?_)
  rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv contDiff_const,
    List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_const, Pi.zero_apply]

end FormalEvaluations

/-! ### Polynomial Jet Formula and Multilinear Compatibility -/

section JetAndMultilinear

/-- Truncated degree-`N` polynomial curve `P_N(s) = ∑_{j=0}^N s^j Y_j` associated with a formal
series `Y : HahnSeries ℕ E`. -/
def jetPoly {E : Type*} [AddCommMonoid E] [Module ℝ E] (Y : HahnSeries ℕ E) (N : ℕ) (s : ℝ) : E :=
  ∑ j ∈ Finset.range (N + 1), s ^ j • Y.coeff j

/-- Definitional unfolding of `jetPoly`. -/
theorem jetPoly_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Y : HahnSeries ℕ E) (N : ℕ) (s : ℝ) :
    jetPoly Y N s = ∑ j ∈ Finset.range (N + 1), s ^ j • Y.coeff j := by rfl

@[simp, grind =] theorem jetPoly_zero_right {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Y : HahnSeries ℕ E) (N : ℕ) : jetPoly Y N 0 = Y.coeff 0 := by
  rw [jetPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; rw [zero_pow hj, zero_smul]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim

/-- On a real normed space `E`, the polynomial curve `jetPoly Y N : ℝ → E` is `C^∞`. -/
theorem contDiff_jetPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : HahnSeries ℕ E) (N : ℕ) : ContDiff ℝ ∞ (jetPoly Y N) := by
  exact ContDiff.sum fun j _ ↦ (contDiff_id.pow j).smul contDiff_const

/-- For `m ≤ N`, the `m`-th derivative of `jetPoly Y N` at `0` equals `m! • Y.coeff m`. -/
theorem iteratedDeriv_jetPoly_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : HahnSeries ℕ E) {m N : ℕ} (hmN : m ≤ N) :
    iteratedDeriv m (jetPoly Y N) 0 = (m.factorial : ℝ) • Y.coeff m := by
  have hsum : iteratedDeriv m (jetPoly Y N) 0 =
      ∑ j ∈ Finset.range (N + 1), iteratedDeriv m (fun s : ℝ ↦ s ^ j • Y.coeff j) 0 :=
    iteratedDeriv_fun_sum fun j _ ↦ ((contDiff_id.pow j).smul contDiff_const).contDiffAt
  rw [hsum, Finset.sum_eq_single m]
  · rw [iteratedDeriv_smul_const (contDiff_id.pow m).contDiffAt,
      iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
  · intro j _ hjm
    rw [iteratedDeriv_smul_const (contDiff_id.pow j).contDiffAt,
      iteratedDeriv_fun_pow_zero, ite_eq_right hjm.symm, Nat.cast_zero, zero_smul]
  · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN))).elim

section CombinatorialFaaDiBruno
variable {M : Type*} [AddCommMonoid M] [Module ℝ M]

private lemma prod_factorial_update_succ {r : ℕ} (β : Fin r → ℕ) (i : Fin r) :
    (∏ j : Fin r, ((Function.update β i (β i + 1) j).factorial : ℝ)) =
      ((β i + 1 : ℕ) : ℝ) * ∏ j : Fin r, ((β j).factorial : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((β j).factorial : ℝ)) (Finset.mem_univ i),
    Function.update_self, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma cons_eq_insertNth_comp_perm {r : ℕ} (j : Fin (r + 1)) (x : ℕ) (β : Fin r → ℕ) :
    j.insertNth x β = (Fin.cons x β) ∘ ((finSuccEquiv' j).trans (finSuccEquiv' 0).symm) := by
  funext m; exact Fin.succAboveCases j (by simp) (fun _ ↦ by simp) m

private lemma sum_posCompositions_step_at_index {r k : ℕ} (Ψ : (Fin (r + 1) → ℕ) → M)
    (j : Fin (r + 1)) :
    (∑ β ∈ posCompositions r k, Ψ (j.insertNth 1 β)) +
      (∑ β ∈ posCompositions (r + 1) k,
        ((β j + 1 : ℕ) : ℝ) • Ψ (Function.update β j (β j + 1))) =
      ∑ α ∈ posCompositions (r + 1) (k + 1), (α j : ℝ) • Ψ α := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (posCompositions (r + 1) (k + 1)) (fun α ↦ α j = 1)]
  congr 1
  · refine Finset.sum_bij (fun β _ ↦ j.insertNth 1 β) ?_ ?_ ?_ ?_
    · intro β hβ; obtain ⟨hpos, hsum⟩ := mem_posCompositions.mp hβ
      refine Finset.mem_filter.mpr ⟨mem_posCompositions.mpr ⟨?_, ?_⟩, by simp⟩
      · exact Fin.succAboveCases j (by simp) (fun i ↦ by simpa using hpos i)
      · rw [Fin.sum_univ_succAbove _ j, j.insertNth_apply_same]
        simp only [Fin.insertNth_apply_succAbove]; omega
    · intro β₁ _ β₂ _ h; exact Fin.insertNth_right_injective 1 h
    · intro α hα
      obtain ⟨hα_mem, hα1⟩ := Finset.mem_filter.mp hα
      obtain ⟨hpos, hsum⟩ := mem_posCompositions.mp hα_mem
      refine ⟨Fin.removeNth j α, mem_posCompositions.mpr ⟨fun i ↦ hpos (j.succAbove i), ?_⟩, ?_⟩
      · rw [Fin.sum_univ_succAbove α j, hα1] at hsum
        have hk : ∑ i : Fin r, α (j.succAbove i) = k := by omega
        simpa [Fin.removeNth] using hk
      · exact (Fin.eq_insertNth_iff.mpr ⟨hα1, rfl⟩).symm
    · intro β _; rw [j.insertNth_apply_same, Nat.cast_one, one_smul]
  · refine Finset.sum_bij (fun β _ ↦ Function.update β j (β j + 1)) ?_ ?_ ?_ ?_
    · intro β hβ; obtain ⟨hpos, hsum⟩ := mem_posCompositions.mp hβ
      have hbj : 0 < β j := hpos j
      refine Finset.mem_filter.mpr ⟨mem_posCompositions.mpr ⟨?_, ?_⟩, by simp; omega⟩
      · intro i; by_cases hij : i = j
        · subst hij; simp
        · simpa [hij] using hpos i
      · rw [Fin.sum_univ_succAbove _ j] at hsum ⊢
        simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne j _)]; omega
    · intro β₁ _ β₂ _ h; funext i; by_cases hij : i = j
      · subst hij; have hi := congrFun h i; simp only [Function.update_self] at hi; omega
      · simpa [hij] using congrFun h i
    · intro α hα
      obtain ⟨hα_mem, hα_ne1⟩ := Finset.mem_filter.mp hα
      obtain ⟨hpos, hsum⟩ := mem_posCompositions.mp hα_mem
      have hα_ge2 : 2 ≤ α j := by have := hpos j; omega
      let β : Fin (r + 1) → ℕ := Function.update α j (α j - 1)
      have hupd : Function.update β j (β j + 1) = α := by
        funext i; by_cases hij : i = j
        · subst hij; simp [β]; omega
        · simp [β, hij]
      refine ⟨β, mem_posCompositions.mpr ⟨?_, ?_⟩, hupd⟩
      · intro i; by_cases hij : i = j
        · subst hij; simp [β]; omega
        · simpa [β, hij] using hpos i
      · rw [Fin.sum_univ_succAbove _ j] at hsum ⊢
        simp only [β, Function.update_self, Function.update_of_ne (Fin.succAbove_ne j _)]; omega
    · intro β _; simp

private lemma sum_orderedFinpartition_eq_posCompositions (k : ℕ)
    (Ψ : ∀ r : ℕ, (Fin r → ℕ) → M)
    (hΨ : ∀ (r : ℕ) (α : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), Ψ r (α ∘ σ) = Ψ r α) :
    (∑ c : OrderedFinpartition k,
        (∏ j : Fin c.length, ((c.partSize j).factorial : ℝ)) • Ψ c.length c.partSize) =
      (k.factorial : ℝ) •
        ∑ r ∈ Finset.range (k + 1),
          (r.factorial : ℝ)⁻¹ • ∑ α ∈ posCompositions r k, Ψ r α := by
  induction k generalizing Ψ with
  | zero =>
    rw [Fintype.sum_unique, OrderedFinpartition.default_eq]
    change (∏ _ : Fin 0, ((1 : ℕ).factorial : ℝ)) • Ψ 0 (fun _ ↦ 1) = _
    rw [Subsingleton.elim (fun _ : Fin 0 ↦ 1) 0]; simp [Finset.range_one]
  | succ k ih =>
    rw [← (OrderedFinpartition.extendEquiv k).sum_comp, Fintype.sum_sigma]
    let F : OrderedFinpartition (k + 1) → M := fun d ↦
      (∏ j : Fin d.length, ((d.partSize j).factorial : ℝ)) • Ψ d.length d.partSize
    let Ψ' : ∀ r : ℕ, (Fin r → ℕ) → M := fun r β ↦
      Ψ (r + 1) (Fin.cons 1 β) +
        ∑ i : Fin r, ((β i + 1 : ℕ) : ℝ) • Ψ r (Function.update β i (β i + 1))
    have hextend : ∀ c : OrderedFinpartition k,
        (∑ o : Option (Fin c.length), F (OrderedFinpartition.extendEquiv k ⟨c, o⟩)) =
          (∏ j : Fin c.length, ((c.partSize j).factorial : ℝ)) • Ψ' c.length c.partSize := by
      intro c
      have hcongr : ∀ o : Option (Fin c.length),
          F (OrderedFinpartition.extendEquiv k ⟨c, o⟩) = F (c.extend o) :=
        fun o ↦ congrArg F (OrderedFinpartition.extendEquiv_apply k ⟨c, o⟩)
      simp_rw [hcongr]; rw [Fintype.sum_option, OrderedFinpartition.extend_none]
      simp only [OrderedFinpartition.extend_some]
      change (∏ j : Fin (c.length + 1),
          ((Fin.cons (α := fun _ ↦ ℕ) 1 c.partSize j).factorial : ℝ)) •
          Ψ (c.length + 1) (Fin.cons (α := fun _ ↦ ℕ) 1 c.partSize) +
        (∑ i : Fin c.length,
          (∏ j : Fin c.length,
            ((Function.update c.partSize i (c.partSize i + 1) j).factorial : ℝ)) •
            Ψ c.length (Function.update c.partSize i (c.partSize i + 1))) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.factorial_one, Nat.cast_one, one_mul, Ψ',
        smul_add, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prod_factorial_update_succ, mul_comm, mul_smul]
    change (∑ c : OrderedFinpartition k,
        ∑ o : Option (Fin c.length), F (OrderedFinpartition.extendEquiv k ⟨c, o⟩)) = _
    simp_rw [hextend]
    have hΨ'_sym : ∀ (r : ℕ) (β : Fin r → ℕ) (σ : Equiv.Perm (Fin r)),
        Ψ' r (β ∘ σ) = Ψ' r β := fun r β σ ↦ by
      simp only [Ψ']; congr 1
      · let σ₀ : Equiv.Perm (Fin (r + 1)) :=
          { toFun := Fin.cases 0 fun j ↦ (σ j).succ, invFun := Fin.cases 0 fun j ↦ (σ.symm j).succ
            left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
            right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
        rw [show Fin.cons 1 (β ∘ σ) = (Fin.cons 1 β) ∘ σ₀ from
          funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, hΨ]
      · refine Fintype.sum_equiv σ _ _ fun i ↦ ?_; simp only [Function.comp_apply]; congr 1
        have hupd : Function.update (β ∘ σ) i (β (σ i) + 1) =
            (Function.update β (σ i) (β (σ i) + 1)) ∘ σ := by
          funext j; by_cases hji : j = i
          · subst hji; simp
          · simp [hji, σ.injective.ne hji]
        rw [hupd, hΨ]
    rw [ih Ψ' hΨ'_sym]
    let B : ℕ → M := fun s ↦ (s.factorial : ℝ)⁻¹ • ∑ β ∈ posCompositions s k,
      ∑ i : Fin s, ((β i + 1 : ℕ) : ℝ) • Ψ s (Function.update β i (β i + 1))
    have hsplit : ∀ r : ℕ, (r.factorial : ℝ)⁻¹ • (∑ β ∈ posCompositions r k, Ψ' r β) =
        (r.factorial : ℝ)⁻¹ •
          (∑ β ∈ posCompositions r k, Ψ (r + 1) (Fin.cons 1 β)) + B r := fun r ↦ by
      simp only [Ψ', B, Finset.sum_add_distrib, smul_add]
    have hB_shift : ∑ r ∈ Finset.range (k + 1), B r = ∑ r ∈ Finset.range (k + 1), B (r + 1) := by
      have h1 := Finset.sum_range_succ B (k + 1); have h2 := Finset.sum_range_succ' B (k + 1)
      have hB0 : B 0 = 0 := by simp [B]
      have hBk : B (k + 1) = 0 := by simp [B, posCompositions_eq_empty_of_lt (Nat.lt_succ_self k)]
      rw [hBk, add_zero] at h1; rw [hB0, add_zero] at h2; exact h1.symm.trans h2
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, hB_shift, ← Finset.sum_add_distrib]
    conv_rhs =>
      rw [Finset.sum_range_succ', posCompositions_zero_succ, Finset.sum_empty, smul_zero, add_zero,
        Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ), mul_smul, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hA : (r.factorial : ℝ)⁻¹ • (∑ β ∈ posCompositions r k, Ψ (r + 1) (Fin.cons 1 β)) =
        ((r + 1).factorial : ℝ)⁻¹ •
          ∑ j : Fin (r + 1), ∑ β ∈ posCompositions r k, Ψ (r + 1) (j.insertNth 1 β) := by
      have hsum_j : ∀ β : Fin r → ℕ, (∑ j : Fin (r + 1), Ψ (r + 1) (j.insertNth 1 β)) =
          ((r + 1 : ℕ) : ℝ) • Ψ (r + 1) (Fin.cons 1 β) := fun β ↦ by
        have hperm : ∀ j : Fin (r + 1),
            Ψ (r + 1) (j.insertNth 1 β) = Ψ (r + 1) (Fin.cons 1 β) := fun j ↦ by
          rw [cons_eq_insertNth_comp_perm, hΨ]
        simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ]
      rw [Finset.sum_comm]
      simp_rw [hsum_j, ← Finset.smul_sum, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      congr 1; field_simp [hr1]
    have hB_comm : B (r + 1) = ((r + 1).factorial : ℝ)⁻¹ • ∑ j : Fin (r + 1),
        ∑ β ∈ posCompositions (r + 1) k,
          ((β j + 1 : ℕ) : ℝ) • Ψ (r + 1) (Function.update β j (β j + 1)) := by
      simp only [B]; rw [Finset.sum_comm]
    rw [hA, hB_comm, ← smul_add, ← Finset.sum_add_distrib]
    simp_rw [sum_posCompositions_step_at_index (Ψ (r + 1))]; rw [Finset.sum_comm]
    have hα_sum : (∑ x ∈ posCompositions (r + 1) (k + 1),
          ∑ y : Fin (r + 1), (x y : ℝ) • Ψ (r + 1) x) =
        ((k + 1 : ℕ) : ℝ) • ∑ α ∈ posCompositions (r + 1) (k + 1), Ψ (r + 1) α := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [← Finset.sum_smul, ← Nat.cast_sum, (mem_posCompositions.mp hα).2]
    rw [hα_sum, smul_comm]

end CombinatorialFaaDiBruno

section MainTheorems
variable {E F M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Polynomial jet formula for formal Taylor evaluation: for `G` of class `C^∞` over `ℝ`, any
formal series `Y : HahnSeries ℕ E`, and any truncation degree `N` with `k ≤ N`, the degree-`k`
coefficient of `formalTaylorEval G Y` equals `(k!)⁻¹` times the `k`-th derivative at `0` of
`s ↦ G (jetPoly Y N s)`. -/
theorem coeff_formalTaylorEval_eq_iteratedDeriv {G : E → M} (hG : ContDiff ℝ ∞ G)
    (Y : HahnSeries ℕ E) {k N : ℕ} (hkN : k ≤ N) :
    (formalTaylorEval G Y).coeff k =
      (k.factorial : ℝ)⁻¹ • iteratedDeriv k (fun s : ℝ ↦ G (jetPoly Y N s)) 0 := by
  have hcomp : iteratedDeriv k (G ∘ jetPoly Y N) 0 = ∑ c : OrderedFinpartition k,
      iteratedFDeriv ℝ c.length G (jetPoly Y N 0) fun j ↦
        iteratedDeriv (c.partSize j) (jetPoly Y N) 0 :=
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hG.contDiffAt
      (contDiff_jetPoly Y N).contDiffAt (by simp)
  change (formalTaylorEval G Y).coeff k = (k.factorial : ℝ)⁻¹ • iteratedDeriv k (G ∘ jetPoly Y N) 0
  rw [hcomp, jetPoly_zero_right]
  let Ψ : ∀ r : ℕ, (Fin r → ℕ) → M := fun r α ↦
    iteratedFDeriv ℝ r G (Y.coeff 0) fun j ↦ Y.coeff (α j)
  have hterm : ∀ c : OrderedFinpartition k,
      (iteratedFDeriv ℝ c.length G (Y.coeff 0) fun j ↦
        iteratedDeriv (c.partSize j) (jetPoly Y N) 0) =
      (∏ j : Fin c.length, ((c.partSize j).factorial : ℝ)) • Ψ c.length c.partSize := fun c ↦ by
    rw [show (fun j : Fin c.length ↦ iteratedDeriv (c.partSize j) (jetPoly Y N) 0) =
      fun j ↦ ((c.partSize j).factorial : ℝ) • Y.coeff (c.partSize j) from
      funext fun j ↦ iteratedDeriv_jetPoly_zero Y ((c.partSize_le j).trans hkN),
      ContinuousMultilinearMap.map_smul_univ]
  simp_rw [hterm]
  rw [sum_orderedFinpartition_eq_posCompositions k Ψ (fun r α σ ↦
      iteratedFDeriv_comp_perm_of_contDiff_infty hG (Y.coeff 0) (fun j ↦ Y.coeff (α j)) σ),
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), coeff_formalTaylorEval]

/-- Specialized polynomial jet formula at truncation degree `N = k`: the degree-`k` coefficient of
`formalTaylorEval G Y` equals `(k!)⁻¹` times `iteratedDeriv k (fun s ↦ G (jetPoly Y k s)) 0`. -/
theorem coeff_formalTaylorEval_eq_iteratedDeriv_self {G : E → M} (hG : ContDiff ℝ ∞ G)
    (Y : HahnSeries ℕ E) (k : ℕ) :
    (formalTaylorEval G Y).coeff k =
      (k.factorial : ℝ)⁻¹ • iteratedDeriv k (fun s : ℝ ↦ G (jetPoly Y k s)) 0 :=
  coeff_formalTaylorEval_eq_iteratedDeriv hG Y le_rfl

private lemma iteratedDeriv_clm_apply {c : ℝ → V →L[ℝ] W} {u : ℝ → V}
    (hc : ContDiff ℝ ∞ c) (hu : ContDiff ℝ ∞ u) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun t ↦ (c t) (u t)) s = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) • (iteratedDeriv j c s) (iteratedDeriv (k - j) u s) := by
  induction k generalizing c u with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun t ↦ (c t) (u t)) = fun t ↦ deriv c t (u t) + c t (deriv u t) :=
      funext fun t ↦ deriv_clm_apply (hc.differentiable (by simp) t) (hu.differentiable (by simp) t)
    have hc' : ContDiff ℝ ∞ (deriv c) := hc.iterate_deriv 1
    have hu' : ContDiff ℝ ∞ (deriv u) := hu.iterate_deriv 1
    rw [iteratedDeriv_succ', hderiv,
      iteratedDeriv_fun_add ((hc'.clm_apply hu).contDiffAt.of_le (by simp))
        ((hc.clm_apply hu').contDiffAt.of_le (by simp)), ih hc' hu, ih hc hu']
    let f : ℕ → W := fun j ↦ (iteratedDeriv j c s) (iteratedDeriv (k + 1 - j) u s)
    have h1 : (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) • (iteratedDeriv j (deriv c) s) (iteratedDeriv (k - j) u s)) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) • f (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [f, ← iteratedDeriv_succ', Nat.succ_sub_succ_eq_sub]
    have h2 : (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) • (iteratedDeriv j c s) (iteratedDeriv (k - j) (deriv u) s)) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) • f j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [f, ← iteratedDeriv_succ', show k - j + 1 = k + 1 - j by omega]
    change _ = ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) • f j
    rw [h1, h2, Finset.sum_range_succ _ k, Finset.sum_range_succ' _ k,
      Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ _ k]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_smul,
      Nat.choose_succ_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    abel

/-- Cauchy-product compatibility of `formalTaylorEval` with continuous linear map evaluation:
for `L : E → V →L[ℝ] W` and `w : E → V` of class `C^∞`, the degree-`k` coefficient of
`formalTaylorEval (fun y ↦ (L y) (w y)) Y` is the discrete convolution of the coefficients of
`formalTaylorEval L Y` and `formalTaylorEval w Y`. -/
theorem formalTaylorEval_clm_apply {L : E → V →L[ℝ] W} {w : E → V}
    (hL : ContDiff ℝ ∞ L) (hw : ContDiff ℝ ∞ w) (Y : HahnSeries ℕ E) (k : ℕ) :
    (formalTaylorEval (fun y ↦ (L y) (w y)) Y).coeff k = ∑ j ∈ Finset.range (k + 1),
      ((formalTaylorEval L Y).coeff j) ((formalTaylorEval w Y).coeff (k - j)) := by
  have hP : ContDiff ℝ ∞ (jetPoly Y k) := contDiff_jetPoly Y k
  rw [coeff_formalTaylorEval_eq_iteratedDeriv_self (hL.clm_apply hw) Y k,
    iteratedDeriv_clm_apply (c := fun s ↦ L (jetPoly Y k s)) (u := fun s ↦ w (jetPoly Y k s))
      (hL.comp hP) (hw.comp hP) k 0, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_formalTaylorEval_eq_iteratedDeriv hL Y hjk,
    coeff_formalTaylorEval_eq_iteratedDeriv hw Y (Nat.sub_le k j),
    smul_apply, map_smul, smul_smul, smul_smul]
  congr 1
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hkj_ne : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero
  have hcast : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) = (k.factorial : ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  field_simp [hk_ne, hj_ne, hkj_ne]; linarith [hcast]

private lemma coeff_formalTaylorEval_clm_comp (T : M →L[ℝ] W) {G : E → M}
    (hG : ContDiff ℝ ∞ G) (Y : HahnSeries ℕ E) (k : ℕ) :
    (formalTaylorEval (fun y ↦ T (G y)) Y).coeff k = T ((formalTaylorEval G Y).coeff k) := by
  rw [formalTaylorEval_clm_apply contDiff_const hG Y k, formalTaylorEval_const,
    Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; rw [coeff_constSeries_of_ne_zero T hj, zero_apply]
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))).elim

private lemma formalMultilinearEval_curryLeft {m : ℕ}
    (A : HahnSeries ℕ (E [×(m + 1)]→L[ℝ] F)) (X : Fin (m + 1) → HahnSeries ℕ E) :
    formalMultilinearEval (ofCoeff fun d' ↦ ∑ d₀ ∈ Finset.range (d' + 1),
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F (A.coeff d₀))
        ((X 0).coeff (d' - d₀))) (fun j : Fin m ↦ X j.succ) = formalMultilinearEval A X := by
  ext k; simp only [coeff_formalMultilinearEval, coeff_ofCoeff]
  simp_rw [sum_apply, continuousMultilinearCurryLeftEquiv_apply]; rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ ↦ Fin.cons p.2 (Fin.cons (p.1 0 - p.2) (Fin.tail p.1))) ?_ ?_ ?_ ?_
  · rintro ⟨δ, d₀⟩ hp; obtain ⟨hδ, hd₀⟩ := Finset.mem_sigma.mp hp; dsimp only at hδ hd₀ ⊢
    rw [Finset.Nat.mem_antidiagonalTuple] at hδ ⊢
    have hd₀_le : d₀ ≤ δ 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₀)
    rw [Fin.sum_cons, Fin.sum_cons]; rw [Fin.sum_univ_succ] at hδ; simp only [Fin.tail]; omega
  · rintro ⟨δ₁, d₁⟩ hp₁ ⟨δ₂, d₂⟩ hp₂ heq; dsimp only at heq
    have hd1 : d₁ ≤ δ₁ 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).2)
    have hd2 : d₂ ≤ δ₂ 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).2)
    obtain ⟨rfl, htail⟩ := Fin.cons_inj.mp heq; obtain ⟨hsub, htail'⟩ := Fin.cons_inj.mp htail
    refine Sigma.mk.inj_iff.mpr ⟨?_, HEq.rfl⟩; funext i
    exact Fin.cases (by omega) (fun j ↦ congrFun htail' j) i
  · intro d hd; rw [Finset.Nat.mem_antidiagonalTuple] at hd
    let δ : Fin (m + 1) → ℕ := Fin.cons (d 0 + d 1) fun j : Fin m ↦ d j.succ.succ
    refine ⟨⟨δ, d 0⟩, Finset.mem_sigma.mpr ⟨?_, by simp [δ]⟩, ?_⟩
    · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_cons]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hd
      change d 0 + (d 1 + ∑ j : Fin m, d j.succ.succ) = k at hd; omega
    · dsimp only; funext l; refine Fin.cases rfl (fun i ↦ Fin.cases ?_ (fun _ ↦ rfl) i) l; simp [δ]
  · rintro ⟨δ, d₀⟩ _; dsimp only; simp only [Fin.cons_zero]
    congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Multilinear compatibility of `formalTaylorEval`: for a `C^∞` family of continuous
`m`-multilinear maps `H : E → E [×m]→L[ℝ] F` and `C^∞` vector maps `g : Fin m → E → E`,
`formalTaylorEval (fun y ↦ H y (fun i ↦ g i y)) Y` equals the formal multilinear Cauchy evaluation
`formalMultilinearEval (formalTaylorEval H Y) (fun i ↦ formalTaylorEval (g i) Y)`. -/
theorem formalTaylorEval_multilinear_apply {m : ℕ} {H : E → E [×m]→L[ℝ] F} {g : Fin m → E → E}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (Y : HahnSeries ℕ E) :
    formalTaylorEval (fun y ↦ H y fun i ↦ g i y) Y =
      formalMultilinearEval (formalTaylorEval H Y) fun i ↦ formalTaylorEval (g i) Y := by
  induction m with
  | zero =>
    let I := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
    have heq : (fun y ↦ H y fun i ↦ g i y) = fun y ↦ I (H y) := by
      funext y; change H y (fun i ↦ g i y) = continuousMultilinearCurryFin0 ℝ E F (H y)
      rw [continuousMultilinearCurryFin0_apply, Subsingleton.elim (fun i ↦ g i y) 0]
    rw [heq, formalMultilinearEval_zero_args]; ext k
    rw [coeff_formalTaylorEval_clm_comp I hH Y k, coeff_ofCoeff]; rfl
  | succ m ih =>
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
    let CLM := C.toContinuousLinearEquiv.toContinuousLinearMap
    let H₁ : E → E [×m]→L[ℝ] F := fun y ↦ (CLM (H y)) (g 0 y)
    have hH₁ : ContDiff ℝ ∞ H₁ := (CLM.contDiff.comp hH).clm_apply (hg 0)
    have heq : (fun y ↦ H y fun i ↦ g i y) = fun y ↦ H₁ y fun j ↦ g j.succ y := by
      funext y; change H y (fun i ↦ g i y) = H y (Fin.cons (g 0 y) fun j ↦ g j.succ y)
      congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [heq, ih hH₁ (fun j ↦ hg j.succ)]
    have hcoeff : formalTaylorEval H₁ Y = ofCoeff fun d' ↦ ∑ d₀ ∈ Finset.range (d' + 1),
        (C ((formalTaylorEval H Y).coeff d₀)) ((formalTaylorEval (g 0) Y).coeff (d' - d₀)) := by
      apply HahnSeries.ext; funext d'
      change (formalTaylorEval (fun y ↦ (CLM (H y)) (g 0 y)) Y).coeff d' = _
      rw [formalTaylorEval_clm_apply (L := fun y ↦ CLM (H y)) (w := g 0)
        (CLM.contDiff.comp hH) (hg 0) Y d', coeff_ofCoeff]
      refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
      rw [coeff_formalTaylorEval_clm_comp CLM hH Y d₀]; rfl
    rw [hcoeff]
    exact formalMultilinearEval_curryLeft (formalTaylorEval H Y) (fun i ↦ formalTaylorEval (g i) Y)

/-- Formal tree-grafting recurrence for elementary differentials: for a `C^∞` vector field
`f : E → E` and `m` child rooted trees `t' : Fin m → RootedTree`, formal Taylor evaluation of
`elementaryDiff f (graft (List.ofFn t'))` equals formal multilinear evaluation of
`formalTaylorEval (iteratedFDeriv ℝ m f) Y` on the child formal series. -/
theorem formalTaylorEval_elementaryDiff_graft_ofFn {m : ℕ} {f : E → E} (hf : ContDiff ℝ ∞ f)
    (t' : Fin m → RootedTree) (Y : HahnSeries ℕ E) :
    formalTaylorEval (elementaryDiff f (graft (List.ofFn t'))) Y =
      formalMultilinearEval (formalTaylorEval (iteratedFDeriv ℝ m f) Y)
        fun i ↦ formalTaylorEval (elementaryDiff f (t' i)) Y := by
  rw [funext (elementaryDiff_graft_ofFn hf t')]
  exact formalTaylorEval_multilinear_apply (hf.iteratedFDeriv_right (by simp))
    (fun i ↦ contDiff_elementaryDiff hf (t' i)) Y

end MainTheorems
end JetAndMultilinear

end PaperLib.NumericalAnalysis.BSeries
