module

public import PaperLib.RepresentationTheory.InvariantTheory.OrthogonalTrace.FirstFundamental
public import PaperLib.RepresentationTheory.InvariantTheory.OrthogonalTrace.TraceForms

import Mathlib.Data.Fintype.Perm
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Trace-Form Generation of `O(m, ℝ)`-Invariant Alternating Forms on Symmetric Matrices

This module proves that $O(m, \mathbb{R})$-invariant continuous alternating forms on
`selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)` are generated under wedge products in
`AltAlgebra` by the odd trace forms `((Matrix.symIdForm m) ^ (4 * j + 1)).trace` with
$2 j + 1 \le m$, characterizes the $I_m$-horizontal invariant subalgebra ($1 \le j$), and proves
$1$-dimensional proportionality in top horizontal degree $(n - 1)(2 n + 1)$ when $m = 2 n$.

## Main declarations

- `Matrix.of_mem_adjoin_symTraceForm_iff_orthogonalGroup_invariant`,
  `Matrix.of_mem_adjoin_symTraceForm_of_orthogonalGroup_invariant`: trace-form generation of
  $O(m, \mathbb{R})$-invariant alternating forms on `m × m` real symmetric matrices.
- `Matrix.of_mem_adjoin_symTraceForm_horizontal_iff`,
  `Matrix.of_mem_adjoin_symTraceForm_horizontal_of_orthogonalGroup_invariant`: characterization of
  $I_m$-horizontal $O(m, \mathbb{R})$-invariant alternating forms via generators with $1 \le j$.
- `Matrix.sum_four_mul_add_one_Ico`, `Matrix.exists_smul_prod_symTraceForm_top_degree`:
  $1$-dimensionality in top horizontal degree $(n - 1)(2 n + 1)$ for $m = 2 n$ ($1 \le n$).
- `Matrix.of_symTraceForm_fin_two_one_not_mem_horizontal_adjoin`: hypothesis-sharpness witness on
  $2 \times 2$ real symmetric matrices showing that horizontality cannot be dropped.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Matrix

/-! ### 1. Complete-Pairing Contraction into Products of Matrix Traces -/

section SymTraceGeneration

private lemma alt_ind {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {motive : AltAlgebra E → Prop} (x : AltAlgebra E) (h0 : motive 0)
    (hof : ∀ k (φ : E [⋀^Fin k]→L[ℝ] ℝ), motive (AltAlgebra.of k φ))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  DirectSum.induction_on x h0 hof hadd

private def symOuter {m : ℕ} (u w : Fin m → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  ⟨Matrix.of fun a b ↦ u a * w b + w a * u b, by
    change star (Matrix.of fun a b ↦ u a * w b + w a * u b) = _
    ext a b; simp [add_comm, mul_comm]⟩

private lemma symOuter_congr {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u w : Fin m → ℝ) :
    Matrix.symmetricCongruenceLinearMap M (symOuter u w) = symOuter (M *ᵥ u) (M *ᵥ w) := by
  ext a b
  simp only [Matrix.coe_symmetricCongruenceLinearMap_apply, symOuter,
    Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma eq_half_sum_symOuter {m : ℕ}
    (H : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    H = (1 / 2 : ℝ) • ∑ p : Fin m × Fin m,
      (H : Matrix (Fin m) (Fin m) ℝ) p.1 p.2 • symOuter (Pi.single p.1 1) (Pi.single p.2 1) := by
  ext a b
  have hcoe : ((∑ p : Fin m × Fin m,
        (H : Matrix (Fin m) (Fin m) ℝ) p.1 p.2 •
          symOuter (Pi.single p.1 1) (Pi.single p.2 1) :
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
      Matrix (Fin m) (Fin m) ℝ) =
      ∑ p : Fin m × Fin m, (H : Matrix (Fin m) (Fin m) ℝ) p.1 p.2 •
        (symOuter (Pi.single p.1 1) (Pi.single p.2 1) : Matrix (Fin m) (Fin m) ℝ) :=
    map_sum (Submodule.subtype _) _ _
  rw [SetLike.val_smul, hcoe, Matrix.smul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, symOuter, Matrix.of_apply, Pi.single_apply, smul_eq_mul]
  have hrow : ∀ i : Fin m, ∑ j : Fin m, (H : Matrix (Fin m) (Fin m) ℝ) i j *
      ((if a = i then (1 : ℝ) else 0) * (if b = j then 1 else 0) +
        (if a = j then 1 else 0) * (if b = i then 1 else 0)) =
      (if a = i then (H : Matrix (Fin m) (Fin m) ℝ) i b else 0) +
        (if b = i then (H : Matrix (Fin m) (Fin m) ℝ) i a else 0) := fun i ↦ by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single b
        (fun j _ hjb ↦ by simp [Ne.symm hjb])
        (fun hb ↦ absurd (Finset.mem_univ b) hb)]
      by_cases hai : a = i <;> simp [hai]
    · rw [Finset.sum_eq_single a
        (fun j _ hja ↦ by simp [Ne.symm hja])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      by_cases hbi : b = i <;> simp [hbi]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [selfAdjoint.coe_apply_comm H b a]; ring

private lemma symOuter_update {m k : ℕ} (v : Fin (2 * k) → Fin m → ℝ) (i : Fin (2 * k))
    (w : Fin m → ℝ) :
    (fun r : Fin k ↦ symOuter (Function.update v i w ⟨2 * r.1, by omega⟩)
      (Function.update v i w ⟨2 * r.1 + 1, by omega⟩)) =
      Function.update
        (fun r : Fin k ↦ symOuter (v ⟨2 * r.1, by omega⟩) (v ⟨2 * r.1 + 1, by omega⟩))
        ⟨i.1 / 2, by omega⟩
        (if i.1 % 2 = 0 then symOuter w (v ⟨2 * (i.1 / 2) + 1, by omega⟩)
          else symOuter (v ⟨2 * (i.1 / 2), by omega⟩) w) := by
  let r₀ : Fin k := ⟨i.1 / 2, by omega⟩
  funext r
  by_cases hr : r = r₀
  · subst hr; rw [Function.update_self]
    by_cases hmod : i.1 % 2 = 0
    · have h0 : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * k)) = i := Fin.ext (by simp; omega)
      have h1 : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * k)) ≠ i :=
        fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      change symOuter (Function.update v i w ⟨2 * (i.1 / 2), by omega⟩)
        (Function.update v i w ⟨2 * (i.1 / 2) + 1, by omega⟩) = _
      rw [ite_eq_left hmod, h0, Function.update_self, Function.update_of_ne h1]
    · have h1 : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * k)) = i := Fin.ext (by simp; omega)
      have h0 : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * k)) ≠ i :=
        fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      change symOuter (Function.update v i w ⟨2 * (i.1 / 2), by omega⟩)
        (Function.update v i w ⟨2 * (i.1 / 2) + 1, by omega⟩) = _
      rw [ite_eq_right hmod, h1, Function.update_self, Function.update_of_ne h0]
  · rw [Function.update_of_ne hr]
    have h0 : (⟨2 * r.1, by omega⟩ : Fin (2 * k)) ≠ i :=
      fun h ↦ hr (Fin.ext (by have := congrArg Fin.val h; simp [r₀] at this ⊢; omega))
    have h1 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * k)) ≠ i :=
      fun h ↦ hr (Fin.ext (by have := congrArg Fin.val h; simp [r₀] at this ⊢; omega))
    simp [Function.update_of_ne h0, Function.update_of_ne h1]

private def symOuterPullback {m k : ℕ}
    (ω : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * k) ↦ Fin m → ℝ) ℝ where
  toFun v := ω fun r ↦ symOuter (v ⟨2 * r.1, by omega⟩) (v ⟨2 * r.1 + 1, by omega⟩)
  map_update_add' := fun {dec} v i x y ↦ by
    have hdec : dec = instDecidableEqFin (2 * k) := Subsingleton.elim _ _
    subst hdec
    have hlin : (if i.1 % 2 = 0 then symOuter (x + y) (v ⟨2 * (i.1 / 2) + 1, by omega⟩)
        else symOuter (v ⟨2 * (i.1 / 2), by omega⟩) (x + y)) =
        (if i.1 % 2 = 0 then symOuter x (v ⟨2 * (i.1 / 2) + 1, by omega⟩)
          else symOuter (v ⟨2 * (i.1 / 2), by omega⟩) x) +
        (if i.1 % 2 = 0 then symOuter y (v ⟨2 * (i.1 / 2) + 1, by omega⟩)
          else symOuter (v ⟨2 * (i.1 / 2), by omega⟩) y) := by
      split_ifs <;> { ext a b; simp [symOuter]; ring }
    have h1 := congrArg ω (symOuter_update v i (x + y))
    have h2 := congrArg ω (symOuter_update v i x)
    have h3 := congrArg ω (symOuter_update v i y)
    have hadd := ω.toAlternatingMap.toMultilinearMap.map_update_add
      (fun r : Fin k ↦ symOuter (v ⟨2 * r.1, by omega⟩) (v ⟨2 * r.1 + 1, by omega⟩))
      ⟨i.1 / 2, by omega⟩
      (if i.1 % 2 = 0 then symOuter x (v ⟨2 * (i.1 / 2) + 1, by omega⟩)
        else symOuter (v ⟨2 * (i.1 / 2), by omega⟩) x)
      (if i.1 % 2 = 0 then symOuter y (v ⟨2 * (i.1 / 2) + 1, by omega⟩)
        else symOuter (v ⟨2 * (i.1 / 2), by omega⟩) y)
    rw [hlin] at h1
    exact h1.trans (hadd.trans (congrArg₂ (· + ·) h2.symm h3.symm))
  map_update_smul' := fun {dec} v i c x ↦ by
    have hdec : dec = instDecidableEqFin (2 * k) := Subsingleton.elim _ _
    subst hdec
    have hlin : (if i.1 % 2 = 0 then symOuter (c • x) (v ⟨2 * (i.1 / 2) + 1, by omega⟩)
        else symOuter (v ⟨2 * (i.1 / 2), by omega⟩) (c • x)) =
        c • (if i.1 % 2 = 0 then symOuter x (v ⟨2 * (i.1 / 2) + 1, by omega⟩)
          else symOuter (v ⟨2 * (i.1 / 2), by omega⟩) x) := by
      split_ifs <;> { ext a b; simp [symOuter]; ring }
    have h1 := congrArg ω (symOuter_update v i (c • x))
    have h2 := congrArg ω (symOuter_update v i x)
    have hsmul := ω.toAlternatingMap.toMultilinearMap.map_update_smul
      (fun r : Fin k ↦ symOuter (v ⟨2 * r.1, by omega⟩) (v ⟨2 * r.1 + 1, by omega⟩))
      ⟨i.1 / 2, by omega⟩ c
      (if i.1 % 2 = 0 then symOuter x (v ⟨2 * (i.1 / 2) + 1, by omega⟩)
        else symOuter (v ⟨2 * (i.1 / 2), by omega⟩) x)
    rw [hlin] at h1
    exact h1.trans (hsmul.trans (congrArg (c • ·) h2.symm))

private def blockTraceProd (m : ℕ) :
    ∀ Ls : List ℕ, (Fin Ls.sum → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) → ℝ
  | [], _ => 1
  | L :: Ls, H =>
    (List.ofFn fun t : Fin L ↦ (H (Fin.castAdd Ls.sum t) : Matrix (Fin m) (Fin m) ℝ)).prod.trace *
      blockTraceProd m Ls (fun t ↦ H (Fin.natAdd L t))

private lemma list_prod_symIdForm_trace_homog (m : ℕ) (Ls : List ℕ) :
    (Ls.map fun L ↦ ((symIdForm m) ^ L).trace).prod =
      AltAlgebra.of Ls.sum
        (AltAlgebra.proj Ls.sum ((Ls.map fun L ↦ ((symIdForm m) ^ L).trace).prod)) := by
  induction Ls with
  | nil =>
    change (1 : AltAlgebra _) = AltAlgebra.of 0 (AltAlgebra.proj 0 1)
    rw [AltAlgebra.one_eq_of_zero, AltAlgebra.proj_of]
  | cons r rs ih =>
    have hlhs : ((r :: rs).map fun L ↦ ((symIdForm m) ^ L).trace).prod =
        AltAlgebra.of (r + rs.sum)
          ((symTraceForm m r).wedge
            (AltAlgebra.proj rs.sum ((rs.map fun L ↦ ((symIdForm m) ^ L).trace).prod))) := by
      simp only [List.map_cons, List.prod_cons]
      conv_lhs => arg 2; rw [ih]
      rw [← of_symTraceForm m r, AltAlgebra.of_mul_of]
    change ((r :: rs).map fun L ↦ ((symIdForm m) ^ L).trace).prod =
      AltAlgebra.of (r + rs.sum)
        (AltAlgebra.proj (r + rs.sum) (((r :: rs).map fun L ↦ ((symIdForm m) ^ L).trace).prod))
    rw [hlhs, AltAlgebra.proj_of]

private lemma alternatize_blockTraceProd (m : ℕ) :
    ∀ (Ls : List ℕ) (H : Fin Ls.sum → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)),
      ∑ σ : Equiv.Perm (Fin Ls.sum), Equiv.Perm.sign σ • blockTraceProd m Ls (H ∘ σ) =
        AltAlgebra.proj Ls.sum ((Ls.map fun L ↦ ((symIdForm m) ^ L).trace).prod) H
  | [], H => by
    change ∑ σ : Equiv.Perm (Fin 0), Equiv.Perm.sign σ • (1 : ℝ) =
      AltAlgebra.proj 0 (1 : AltAlgebra _) (H : Fin 0 → _)
    rw [Fintype.sum_unique, show (default : Equiv.Perm (Fin 0)) = 1 from Subsingleton.elim _ _,
      Equiv.Perm.sign_one, one_smul, AltAlgebra.one_eq_of_zero, AltAlgebra.proj_of]
    rfl
  | L :: Ls, H => by
    have hprod : ((L :: Ls).map fun r ↦ ((symIdForm m) ^ r).trace).prod =
        AltAlgebra.of (L + Ls.sum)
          ((symTraceForm m L).wedge
            (AltAlgebra.proj Ls.sum ((Ls.map fun r ↦ ((symIdForm m) ^ r).trace).prod))) := by
      simp only [List.map_cons, List.prod_cons]
      conv_lhs => arg 2; rw [list_prod_symIdForm_trace_homog m Ls]
      rw [← of_symTraceForm m L, AltAlgebra.of_mul_of]
    change _ = AltAlgebra.proj (L + Ls.sum)
      (((L :: Ls).map fun r ↦ ((symIdForm m) ^ r).trace).prod) H
    rw [hprod, AltAlgebra.proj_of]
    exact (wedge_eq_sum_perm_of_eq_sum_perm (symTraceForm m L)
      (AltAlgebra.proj Ls.sum ((Ls.map fun r ↦ ((symIdForm m) ^ r).trace).prod))
      (fun v ↦ (List.ofFn fun t : Fin L ↦ (v t : Matrix (Fin m) (Fin m) ℝ)).prod.trace)
      (blockTraceProd m Ls)
      (fun v ↦ by
        rw [symTraceForm_apply, Algebra.standardIdentity_def, Matrix.trace_sum]
        exact Finset.sum_congr rfl fun τ _ ↦ by
          simp only [Units.smul_def, Matrix.trace_smul, Function.comp_apply])
      (fun w ↦ (alternatize_blockTraceProd m Ls w).symm) H).symm

private def pairSwap (k : ℕ) : Equiv.Perm (Fin (2 * k)) where
  toFun i := ⟨2 * (i.1 / 2) + (1 - i.1 % 2), by omega⟩
  invFun i := ⟨2 * (i.1 / 2) + (1 - i.1 % 2), by omega⟩
  left_inv i := Fin.ext (by simp; omega)
  right_inv i := Fin.ext (by simp; omega)

private def matchSum (m k : ℕ) (τ : Equiv.Perm (Fin (2 * k)))
    (H : Fin k → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : ℝ :=
  ∑ f : { g : Fin (2 * k) → Fin m // ∀ i, g (τ i) = g i },
    ∏ r : Fin k, (H r : Matrix (Fin m) (Fin m) ℝ) (f.1 ⟨2 * r.1, by omega⟩)
      (f.1 ⟨2 * r.1 + 1, by omega⟩)

private lemma sum_pairing_eq_matchSum {m k : ℕ} (σ : Equiv.Perm (Fin (2 * k)))
    (H : Fin k → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    (∑ p : Fin k → Fin m × Fin m,
        (∏ r : Fin k, (H r : Matrix (Fin m) (Fin m) ℝ) (p r).1 (p r).2) *
          pairingMultilinear m k σ (fun i ↦
            Pi.single (if i.1 % 2 = 0 then (p ⟨i.1 / 2, by omega⟩).1
              else (p ⟨i.1 / 2, by omega⟩).2) (1 : ℝ))) =
      matchSum m k (σ * pairSwap k * σ⁻¹) H := by
  classical
  let τ := σ * pairSwap k * σ⁻¹
  let A : Fin k → Matrix (Fin m) (Fin m) ℝ := fun r ↦ (H r : Matrix (Fin m) (Fin m) ℝ)
  let eF : (Fin k → Fin m × Fin m) ≃ (Fin (2 * k) → Fin m) :=
    { toFun := fun p i ↦
        if i.1 % 2 = 0 then (p ⟨i.1 / 2, by omega⟩).1 else (p ⟨i.1 / 2, by omega⟩).2
      invFun := fun f r ↦ (f ⟨2 * r.1, by omega⟩, f ⟨2 * r.1 + 1, by omega⟩)
      left_inv := fun p ↦ funext fun r ↦ Prod.ext (by simp) (by
        have h1 : (2 * r.1 + 1) % 2 = 1 := by omega
        have h2 : (2 * r.1 + 1) / 2 = r.1 := by omega
        simp [h1, h2])
      right_inv := fun f ↦ funext fun i ↦ by
        by_cases hm : i.1 % 2 = 0
        · simp only [hm, ite_true]; congr 1; exact Fin.ext (by simp; omega)
        · simp only [hm, ite_false]; congr 1; exact Fin.ext (by simp; omega) }
  change (∑ p : Fin k → Fin m × Fin m,
      (∏ r : Fin k, A r (p r).1 (p r).2) *
        pairingMultilinear m k σ (fun i ↦ Pi.single (eF p i) (1 : ℝ))) = _
  have hsum_eq : (∑ p : Fin k → Fin m × Fin m,
        (∏ r : Fin k, A r (p r).1 (p r).2) *
          pairingMultilinear m k σ (fun i ↦ Pi.single (eF p i) (1 : ℝ))) =
      ∑ f : Fin (2 * k) → Fin m,
        (∏ r : Fin k, A r (f ⟨2 * r.1, by omega⟩) (f ⟨2 * r.1 + 1, by omega⟩)) *
          pairingMultilinear m k σ (fun i ↦ Pi.single (f i) (1 : ℝ)) := by
    refine Fintype.sum_equiv eF _ _ fun p ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hr := congrFun (eF.left_inv p) r
    have hr1 : eF p ⟨2 * r.1, by omega⟩ = (p r).1 := congrArg Prod.fst hr
    have hr2 : eF p ⟨2 * r.1 + 1, by omega⟩ = (p r).2 := congrArg Prod.snd hr
    rw [hr1, hr2]
  rw [hsum_eq]
  have hpair : ∀ f : Fin (2 * k) → Fin m,
      pairingMultilinear m k σ (fun i ↦ Pi.single (f i) (1 : ℝ)) =
        if ∀ i, f (τ i) = f i then 1 else 0 := fun f ↦ by
    rw [pairingMultilinear_apply]
    have hsingle : ∀ a b : Fin m,
        dotProduct (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) = if a = b then 1 else 0 :=
      fun a b ↦ by
        rw [dotProduct, Finset.sum_eq_single a
          (fun c _ hca ↦ by simp [Pi.single_apply, hca])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]
        by_cases hab : a = b <;> simp [hab]
    simp_rw [hsingle, Finset.prod_boole]
    by_cases hall : ∀ i, f (τ i) = f i
    · rw [ite_eq_left hall, ite_eq_left]; intro r _
      have h := hall (σ ⟨2 * r.1 + 1, by omega⟩)
      have hτ : τ (σ ⟨2 * r.1 + 1, by omega⟩) = σ ⟨2 * r.1, by omega⟩ := by
        simp only [τ, Equiv.Perm.mul_apply]
        have hinv : σ⁻¹ (σ ⟨2 * r.1 + 1, by omega⟩) = ⟨2 * r.1 + 1, by omega⟩ :=
          σ.symm_apply_apply _
        rw [hinv]; congr 1; exact Fin.ext (by simp [pairSwap]; omega)
      rwa [hτ] at h
    · rw [ite_eq_right hall, ite_eq_right]; intro hprod; apply hall; intro i
      let j : Fin (2 * k) := σ⁻¹ i
      let r : Fin k := ⟨j.1 / 2, by omega⟩
      have hj : σ j = i := σ.apply_symm_apply i
      have hr := hprod r (Finset.mem_univ r)
      have hτi : τ i = σ (pairSwap k j) := by simp [τ, j]
      rw [hτi]
      by_cases hm : j.1 % 2 = 0
      · have hj0 : (⟨2 * r.1, by omega⟩ : Fin (2 * k)) = j := Fin.ext (by simp [r]; omega)
        have hj1 : pairSwap k j = ⟨2 * r.1 + 1, by omega⟩ :=
          Fin.ext (by simp [pairSwap, r]; omega)
        rw [hj1, ← hr, hj0, hj]
      · have hj1 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * k)) = j := Fin.ext (by simp [r]; omega)
        have hj0 : pairSwap k j = ⟨2 * r.1, by omega⟩ :=
          Fin.ext (by simp [pairSwap, r]; omega)
        rw [hj0, hr, hj1, hj]
  simp_rw [hpair, mul_boole]
  rw [← Finset.sum_filter, matchSum, ← Finset.sum_coe_sort]
  refine Finset.sum_bij (fun (f : { x : Fin (2 * k) → Fin m // x ∈ Finset.univ.filter _ }) _ ↦
      ⟨f.1, (Finset.mem_filter.mp f.2).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _))
    (fun g _ ↦ ⟨⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma trace_ofFn_eq_sum_cycle (m : ℕ) :
    ∀ {L : ℕ} (hL : 0 < L) (A : Fin L → Matrix (Fin m) (Fin m) ℝ),
      (List.ofFn A).prod.trace =
        ∑ a : Fin L → Fin m, ∏ t : Fin L, A t (a t) (a ⟨(t.1 + 1) % L, Nat.mod_lt _ hL⟩) := by
  intro L hL A
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have hmat : ∀ (r : ℕ) (B : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ) (i j : Fin m),
      (List.ofFn B).prod i j =
        ∑ c : Fin r → Fin m, B 0 i (Fin.snoc (α := fun _ ↦ Fin m) c j 0) *
          ∏ t : Fin r, B t.succ (c t) (Fin.snoc (α := fun _ ↦ Fin m) c j t.succ) := by
    intro r
    induction r with
    | zero =>
      intro B i j
      rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      simp [List.ofFn_succ, Fin.snoc]
    | succ r ih =>
      intro B i j
      rw [List.ofFn_succ' (f := B), List.prod_concat, Matrix.mul_apply]
      simp_rw [ih (fun t : Fin (r + 1) ↦ B t.castSucc) i]
      simp_rw [Finset.sum_mul, mul_assoc]
      let eSnoc : (Fin (r + 1) → Fin m) ≃ (Fin r → Fin m) × Fin m :=
        { toFun := fun c ↦ (Fin.init c, c (Fin.last r))
          invFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin m) p.1 p.2
          left_inv := fun c ↦ by simp [Fin.snoc_init_self]
          right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv eSnoc
        (fun c ↦ B 0 i (Fin.snoc (α := fun _ ↦ Fin m) c j 0) *
          ∏ t : Fin (r + 1), B t.succ (c t) (Fin.snoc (α := fun _ ↦ Fin m) c j t.succ))
        (fun p : (Fin r → Fin m) × Fin m ↦
          B (Fin.castSucc 0) i (Fin.snoc (α := fun _ ↦ Fin m) p.1 p.2 0) *
            ((∏ t : Fin r, B t.succ.castSucc (p.1 t)
              (Fin.snoc (α := fun _ ↦ Fin m) p.1 p.2 t.succ)) * B (Fin.last (r + 1)) p.2 j))
        fun c ↦ ?_).symm
      simp only [eSnoc, Equiv.coe_fn_mk]
      have h0 : Fin.snoc (α := fun _ ↦ Fin m) (Fin.init c) (c (Fin.last r)) = c :=
        Fin.snoc_init_self c
      rw [h0]
      have hprod_split :
          (∏ t : Fin (r + 1), B t.succ (c t) (Fin.snoc (α := fun _ ↦ Fin m) c j t.succ)) =
          (∏ t : Fin r, B t.castSucc.succ (c t.castSucc)
              (Fin.snoc (α := fun _ ↦ Fin m) c j t.castSucc.succ)) *
            B (Fin.last r).succ (c (Fin.last r))
              (Fin.snoc (α := fun _ ↦ Fin m) c j (Fin.last r).succ) :=
        Fin.prod_univ_castSucc
          (fun t : Fin (r + 1) ↦ B t.succ (c t) (Fin.snoc (α := fun _ ↦ Fin m) c j t.succ))
      rw [hprod_split]
      have h0snoc : Fin.snoc (α := fun _ ↦ Fin m) c j 0 = c 0 := by
        have h : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
        rw [h, Fin.snoc_castSucc]
      have hlast : (Fin.last r).succ = Fin.last (r + 1) := Fin.ext rfl
      rw [h0snoc, hlast, Fin.snoc_last, Fin.castSucc_zero]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hsucc : t.castSucc.succ = t.succ.castSucc := rfl
      rw [hsucc, Fin.snoc_castSucc, Fin.init_def]
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hmat d A]
  let eHead : (Fin (d + 1) → Fin m) ≃ Fin m × (Fin d → Fin m) :=
    { toFun := fun a ↦ (a 0, Fin.tail a)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun a ↦ Fin.cons_self_tail a
      right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv eHead]
  intro a
  simp only [eHead, Equiv.coe_fn_mk, Fin.prod_univ_succ (n := d)]
  congr 1
  · by_cases hd0 : d = 0
    · subst hd0; simp [Fin.snoc]
    · have hlt : 1 < d + 1 := by omega
      have hmod : 1 % (d + 1) = 1 := Nat.mod_eq_of_lt hlt
      have h0c : (0 : Fin (d + 1)) = (⟨0, by omega⟩ : Fin d).castSucc := rfl
      have hsn : Fin.snoc (α := fun _ ↦ Fin m) (Fin.tail a) (a 0) (0 : Fin (d + 1)) =
          a ⟨1, hlt⟩ := by
        rw [h0c, Fin.snoc_castSucc]; rfl
      rw [hsn]; congr 2; exact Fin.ext (by simp [hmod])
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Fin.tail_def]
    congr 1
    by_cases htl : t.1 + 1 = d
    · have htlast : t.succ = Fin.last d := Fin.ext (by simp [htl])
      rw [htlast, Fin.snoc_last]
      congr 1
      exact Fin.ext (by simp [Fin.val_last, Nat.mod_self])
    · have htlt : t.1 + 1 < d := by omega
      have htsucc : t.succ = (⟨t.1 + 1, htlt⟩ : Fin d).castSucc := Fin.ext rfl
      rw [htsucc, Fin.snoc_castSucc]
      congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : t.1 + 1 + 1 < d + 1)])

private lemma matchSum_eq_blockTraceProd (m : ℕ) :
    ∀ (k : ℕ) (τ : Equiv.Perm (Fin (2 * k))),
      (∀ i, τ (τ i) = i) → (∀ i, τ i ≠ i) →
      ∃ (Ls : List ℕ) (π : Equiv.Perm (Fin k)),
        (∃ hsum : Ls.sum = k,
          ∀ H : Fin k → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
            matchSum m k τ H = blockTraceProd m Ls (H ∘ π ∘ Fin.cast hsum)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro τ hτ_inv hτ_ne
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨[], 1, rfl, fun H ↦ ?_⟩
      simp only [matchSum, blockTraceProd, Finset.univ_eq_empty, Finset.prod_empty]
      have huniq : Unique { g : Fin 0 → Fin m // ∀ i, g (τ i) = g i } :=
        { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
          uniq := fun f ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
      rw [Fintype.sum_unique]
    · classical
      let τ₁ := pairSwap k
      have hτ₁_inv : ∀ i, τ₁ (τ₁ i) = i := τ₁.left_inv
      have hτ₁_ne : ∀ i, τ₁ i ≠ i := fun i h ↦ by
        have hv := congrArg Fin.val h; simp [τ₁, pairSwap] at hv; omega
      let ρ : Equiv.Perm (Fin (2 * k)) := τ * τ₁
      have hinv1 : τ₁⁻¹ = τ₁ := Equiv.ext fun j ↦ Equiv.Perm.inv_eq_iff_eq.mpr (hτ₁_inv j).symm
      have hinv2 : τ⁻¹ = τ := Equiv.ext fun j ↦ Equiv.Perm.inv_eq_iff_eq.mpr (hτ_inv j).symm
      have hconj : ∀ n : ℕ, τ₁ * ρ ^ n = (ρ ^ n)⁻¹ * τ₁ := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn =>
          have h1 : τ₁ * ρ = ρ⁻¹ * τ₁ := by
            have hρinv : ρ⁻¹ = τ₁ * τ := by
              rw [show ρ = τ * τ₁ from rfl, _root_.mul_inv_rev, hinv1, hinv2]
            rw [hρinv]
            ext i; simp [ρ]
          calc τ₁ * ρ ^ (n + 1) = (τ₁ * ρ ^ n) * ρ := by rw [pow_succ, mul_assoc]
            _ = (ρ ^ n)⁻¹ * (τ₁ * ρ) := by rw [ihn, mul_assoc]
            _ = ((ρ ^ n)⁻¹ * ρ⁻¹) * τ₁ := by rw [h1, mul_assoc]
            _ = (ρ * ρ ^ n)⁻¹ * τ₁ := by rw [← _root_.mul_inv_rev]
            _ = (ρ ^ (n + 1))⁻¹ * τ₁ := by rw [pow_succ']
      let x₀ : Fin (2 * k) := ⟨0, by omega⟩
      have hx₀_per : x₀ ∈ Function.periodicPts ⇑ρ :=
        ⟨orderOf ρ, (isOfFinOrder_of_finite ρ).orderOf_pos, by
          change (⇑ρ)^[orderOf ρ] x₀ = x₀
          rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
      let L : ℕ := Function.minimalPeriod (⇑ρ) x₀
      have hL_pos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts hx₀_per
      let u (t : Fin L) : Fin (2 * k) := (ρ ^ t.1) x₀
      let w (t : Fin L) : Fin (2 * k) := τ₁ (u t)
      have hu_inj : Function.Injective u := fun t s hts ↦ Fin.ext <| by
        apply Function.iterate_injOn_Iio_minimalPeriod t.2 s.2
        simpa only [u, Equiv.Perm.coe_pow] using hts
      have hw_inj : Function.Injective w := τ₁.injective.comp hu_inj
      have huw_ne : ∀ (t s : Fin L), u t ≠ w s := fun t s hts ↦ by
        have hsum : (ρ ^ (t.1 + s.1)) x₀ = τ₁ x₀ := by
          have h1 : (ρ ^ s.1) (u t) = (ρ ^ s.1) (τ₁ ((ρ ^ s.1) x₀)) := congrArg (ρ ^ s.1) hts
          have h2 : (ρ ^ s.1) (τ₁ ((ρ ^ s.1) x₀)) = τ₁ x₀ := by
            calc (ρ ^ s.1) (τ₁ ((ρ ^ s.1) x₀))
                = ((ρ ^ s.1) * (τ₁ * ρ ^ s.1)) x₀ := rfl
              _ = ((ρ ^ s.1) * ((ρ ^ s.1)⁻¹ * τ₁)) x₀ := by rw [hconj]
              _ = τ₁ x₀ := by simp
          rw [add_comm t.1 s.1, pow_add, Equiv.Perm.mul_apply]
          exact h1.trans h2
        let q := (t.1 + s.1) / 2
        by_cases hpar : (t.1 + s.1) % 2 = 0
        · have heq : t.1 + s.1 = 2 * q := by omega
          rw [heq] at hsum
          have hfix : τ₁ ((ρ ^ q) x₀) = (ρ ^ q) x₀ := by
            calc τ₁ ((ρ ^ q) x₀) = ((τ₁ * ρ ^ q) x₀) := rfl
              _ = ((ρ ^ q)⁻¹ * τ₁) x₀ := by rw [hconj]
              _ = (ρ ^ q)⁻¹ (τ₁ x₀) := rfl
              _ = (ρ ^ q)⁻¹ ((ρ ^ (2 * q)) x₀) := by rw [← hsum]
              _ = (ρ ^ q) x₀ := by rw [show 2 * q = q + q by ring, pow_add]; simp
          exact hτ₁_ne _ hfix
        · have heq : t.1 + s.1 = 2 * q + 1 := by omega
          rw [heq] at hsum
          have hy : τ₁ ((ρ ^ q) x₀) = (ρ ^ (q + 1)) x₀ := by
            calc τ₁ ((ρ ^ q) x₀) = ((τ₁ * ρ ^ q) x₀) := rfl
              _ = (ρ ^ q)⁻¹ (τ₁ x₀) := by rw [hconj]; rfl
              _ = (ρ ^ q)⁻¹ ((ρ ^ (2 * q + 1)) x₀) := by rw [← hsum]
              _ = (ρ ^ (q + 1)) x₀ := by
                  rw [show 2 * q + 1 = q + (q + 1) by ring, pow_add]; simp
          have hfix : τ ((ρ ^ (q + 1)) x₀) = (ρ ^ (q + 1)) x₀ := by
            calc τ ((ρ ^ (q + 1)) x₀) = τ (τ₁ ((ρ ^ q) x₀)) := by rw [← hy]
              _ = (ρ ^ (q + 1)) x₀ := by rw [pow_succ']; rfl
          exact hτ_ne _ hfix
      let rCyc (t : Fin L) : Fin k := ⟨(u t).1 / 2, by omega⟩
      have hrCyc_inj : Function.Injective rCyc := fun t s hts ↦ by
        have hdiv : (u t).1 / 2 = (u s).1 / 2 := congrArg Fin.val hts
        by_cases hmod : (u t).1 % 2 = (u s).1 % 2
        · exact hu_inj (Fin.ext (by omega))
        · exfalso; apply huw_ne t s
          exact Fin.ext (by simp [w, τ₁, pairSwap]; omega)
      have hL_le : L ≤ k := by
        simpa using Fintype.card_le_of_injective rCyc hrCyc_inj
      let S_k : Finset (Fin k) := Finset.univ.image rCyc
      let R_k : Finset (Fin k) := S_kᶜ
      have hcard_S : S_k.card = L := by
        rw [Finset.card_image_of_injective _ hrCyc_inj, Finset.card_univ, Fintype.card_fin]
      have hcard_R : R_k.card = k - L := by
        rw [Finset.card_compl, Fintype.card_fin, hcard_S]
      let eRk : Fin (k - L) ≃ R_k :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_R])).symm
      let split : Fin k ≃ Fin L ⊕ Fin (k - L) :=
        (finCongr (Nat.add_sub_of_le hL_le).symm).trans finSumFinEquiv.symm
      let π : Equiv.Perm (Fin k) := Equiv.ofBijective
        (fun i : Fin k ↦ (split i).elim rCyc (fun j ↦ (eRk j).1))
        (by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨?_, rfl⟩
          refine Function.Injective.comp ?_ split.injective
          rintro (t₁ | j₁) (t₂ | j₂) h
          · exact congrArg Sum.inl (hrCyc_inj h)
          · exfalso
            have h' : rCyc t₁ = (eRk j₂).1 := h
            have hm : (eRk j₂).1 ∈ R_k := (eRk j₂).2
            rw [← h'] at hm
            exact (Finset.mem_compl.mp hm) (Finset.mem_image_of_mem _ (Finset.mem_univ t₁))
          · exfalso
            have h' : (eRk j₁).1 = rCyc t₂ := h
            have hm : (eRk j₁).1 ∈ R_k := (eRk j₁).2
            rw [h'] at hm
            exact (Finset.mem_compl.mp hm) (Finset.mem_image_of_mem _ (Finset.mem_univ t₂))
          · exact congrArg Sum.inr (eRk.injective (Subtype.ext h)))
      have hπ_left : ∀ t : Fin L, π ⟨t.1, by omega⟩ = rCyc t := fun t ↦ by
        change (finSumFinEquiv.symm (Fin.cast (Nat.add_sub_of_le hL_le).symm
          ⟨t.1, by omega⟩)).elim rCyc (fun j ↦ (eRk j).1) = rCyc t
        have h : Fin.cast (Nat.add_sub_of_le hL_le).symm (⟨t.1, by omega⟩ : Fin k) =
            Fin.castAdd (k - L) t := Fin.ext rfl
        rw [h, finSumFinEquiv_symm_apply_castAdd]; rfl
      have hπ_right : ∀ j : Fin (k - L), π ⟨L + j.1, by omega⟩ = (eRk j).1 := fun j ↦ by
        change (finSumFinEquiv.symm (Fin.cast (Nat.add_sub_of_le hL_le).symm
          ⟨L + j.1, by omega⟩)).elim rCyc (fun j ↦ (eRk j).1) = (eRk j).1
        have h : Fin.cast (Nat.add_sub_of_le hL_le).symm (⟨L + j.1, by omega⟩ : Fin k) =
            Fin.natAdd L j := Fin.ext rfl
        rw [h, finSumFinEquiv_symm_apply_natAdd]; rfl
      let C : Finset (Fin (2 * k)) :=
        Finset.univ.filter fun i ↦ (⟨i.1 / 2, by omega⟩ : Fin k) ∈ S_k
      let D : Finset (Fin (2 * k)) := Cᶜ
      have hmem_C_iff : ∀ i : Fin (2 * k), i ∈ C ↔ (∃ t, i = u t) ∨ (∃ t, i = w t) := fun i ↦ by
        simp only [C, S_k, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨t, ht⟩
          have hdiv : (u t).1 / 2 = i.1 / 2 := congrArg Fin.val ht
          by_cases hm : i.1 % 2 = (u t).1 % 2
          · exact Or.inl ⟨t, Fin.ext (by omega)⟩
          · exact Or.inr ⟨t, Fin.ext (by simp [w, τ₁, pairSwap]; omega)⟩
        · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
          · exact ⟨t, rfl⟩
          · exact ⟨t, Fin.ext (by simp [rCyc, w, τ₁, pairSwap]; omega)⟩
      have hτ_w : ∀ t : Fin L, τ (w t) = u ⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ := fun t ↦ by
        have h1 : τ (w t) = (ρ ^ (t.1 + 1)) x₀ := by
          rw [pow_succ']; rfl
        rw [h1]; simp only [u, Equiv.Perm.coe_pow]
        exact (Function.iterate_mod_minimalPeriod_eq (f := ⇑ρ) (x := x₀) (n := t.1 + 1)).symm
      have hmod_pred_succ : ∀ t : Fin L, ((t.1 + L - 1) % L + 1) % L = t.1 := fun t ↦ by
        have hadd : (t.1 + L - 1) + 1 = t.1 + L := by omega
        rw [Nat.mod_add_mod, hadd, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
      have hτ_u : ∀ t : Fin L, τ (u t) = w ⟨(t.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩ := fun t ↦ by
        let s : Fin L := ⟨(t.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
        have hs : (⟨(s.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = t :=
          Fin.ext (hmod_pred_succ t)
        have hw := hτ_w s
        rw [hs] at hw
        rw [← hw, hτ_inv]
      have hτ_mem_C : ∀ i, i ∈ C ↔ τ i ∈ C := fun i ↦ by
        have hstep : ∀ j, j ∈ C → τ j ∈ C := fun j hj ↦ by
          rcases (hmem_C_iff j).mp hj with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · rw [hτ_u]; exact (hmem_C_iff _).mpr (Or.inr ⟨_, rfl⟩)
          · rw [hτ_w]; exact (hmem_C_iff _).mpr (Or.inl ⟨_, rfl⟩)
        exact ⟨hstep i, fun h ↦ by simpa [hτ_inv] using hstep (τ i) h⟩
      let eD : Fin (2 * (k - L)) ≃ D :=
        { toFun := fun i ↦ ⟨⟨2 * (eRk ⟨i.1 / 2, by omega⟩).1.1 + i.1 % 2, by
            have := (eRk ⟨i.1 / 2, by omega⟩).1.2; omega⟩, by
            rw [Finset.mem_compl]; simp only [C, Finset.mem_filter]
            rintro ⟨_, hmem⟩
            have hdiv : (⟨(2 * (eRk ⟨i.1 / 2, by omega⟩).1.1 + i.1 % 2) / 2, by
                have := (eRk ⟨i.1 / 2, by omega⟩).1.2; omega⟩ : Fin k) =
                (eRk ⟨i.1 / 2, by omega⟩).1 := Fin.ext (by simp; omega)
            rw [hdiv] at hmem
            exact (Finset.mem_compl.mp (eRk ⟨i.1 / 2, by omega⟩).2) hmem⟩
          invFun := fun x ↦
            let rx : R_k := ⟨⟨x.1.1 / 2, by omega⟩, by
              simpa [D, R_k, C, Finset.mem_compl, Finset.mem_filter] using x.2⟩
            ⟨2 * (eRk.symm rx).1 + x.1.1 % 2, by have := (eRk.symm rx).2; omega⟩
          left_inv := fun i ↦ Fin.ext <| by
            dsimp only
            have hdiv : (2 * (eRk ⟨i.1 / 2, by omega⟩).1.1 + i.1 % 2) / 2 =
                (eRk ⟨i.1 / 2, by omega⟩).1.1 := by omega
            have hmod : (2 * (eRk ⟨i.1 / 2, by omega⟩).1.1 + i.1 % 2) % 2 = i.1 % 2 := by omega
            have hrx : (⟨⟨(2 * (eRk ⟨i.1 / 2, by omega⟩).1.1 + i.1 % 2) / 2, by
                have := (eRk ⟨i.1 / 2, by omega⟩).1.2; omega⟩, by
                have hm := (eRk ⟨i.1 / 2, by omega⟩).2
                have hfeq : (⟨(2 * (eRk ⟨i.1 / 2, by omega⟩).1.1 + i.1 % 2) / 2, by
                    have := (eRk ⟨i.1 / 2, by omega⟩).1.2; omega⟩ : Fin k) =
                    (eRk ⟨i.1 / 2, by omega⟩).1 := Fin.ext hdiv
                rwa [hfeq]⟩ : R_k) =
                eRk ⟨i.1 / 2, by omega⟩ := Subtype.ext (Fin.ext hdiv)
            rw [hrx, Equiv.symm_apply_apply, hmod]; simp; omega
          right_inv := fun x ↦ Subtype.ext <| Fin.ext <| by
            dsimp only
            let rx : R_k := ⟨⟨x.1.1 / 2, by omega⟩, by
              simpa [D, R_k, C, Finset.mem_compl, Finset.mem_filter] using x.2⟩
            have hdiv : (⟨(2 * (eRk.symm rx).1 + x.1.1 % 2) / 2, by
                have := (eRk.symm rx).2; omega⟩ : Fin (k - L)) = eRk.symm rx :=
              Fin.ext (by simp; omega)
            have hmod : (2 * (eRk.symm rx).1 + x.1.1 % 2) % 2 = x.1.1 % 2 := by omega
            change 2 * (eRk ⟨(2 * (eRk.symm rx).1 + x.1.1 % 2) / 2, _⟩).1.1 +
              (2 * (eRk.symm rx).1 + x.1.1 % 2) % 2 = x.1.1
            rw [hdiv, Equiv.apply_symm_apply, hmod]; change 2 * (x.1.1 / 2) + x.1.1 % 2 = x.1.1
            omega }
      have hτ_mem_D : ∀ i : Fin (2 * k), i ∈ D ↔ τ i ∈ D := fun i ↦ by
        simp only [D, Finset.mem_compl]; exact not_congr (hτ_mem_C i)
      let τ' : Equiv.Perm (Fin (2 * (k - L))) :=
        eD.trans ((Equiv.Perm.subtypePerm τ fun i ↦ (hτ_mem_D i).symm).trans eD.symm)
      have hτ'_inv : ∀ i, τ' (τ' i) = i := fun i ↦ by simp [τ', hτ_inv]
      have hτ'_ne : ∀ i, τ' i ≠ i := fun i h ↦ by
        have heD : eD (τ' i) = eD i := congrArg eD h
        have hsub : (eD (τ' i)).1 = τ (eD i).1 := by simp [τ']
        exact hτ_ne (eD i).1 (hsub.symm.trans (congrArg Subtype.val heD))
      obtain ⟨Ls', π', hsum', ih_eq⟩ := ih (k - L) (by omega) τ' hτ'_inv hτ'_ne
      let π_rem : Equiv.Perm (Fin k) :=
        (finCongr (Nat.add_sub_of_le hL_le).symm).trans
          (finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr 1 π').trans
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hL_le)))))
      refine ⟨L :: Ls', π_rem.trans π, by simp [hsum']; omega, fun H ↦ ?_⟩
      let invMap (p : (Fin L → Fin m) ×
            { g' : Fin (2 * (k - L)) → Fin m // ∀ j, g' (τ' j) = g' j })
          (i : Fin (2 * k)) : Fin m :=
        if hi : i ∈ C then
          if hu : ∃ t, i = u t then p.1 (Classical.choose hu)
          else p.1 ⟨((Classical.choose ((hmem_C_iff i).mp hi |>.resolve_left hu)).1 + 1) % L,
            Nat.mod_lt _ hL_pos⟩
        else p.2.1 (eD.symm ⟨i, Finset.mem_compl.mpr hi⟩)
      have hinvMap_u : ∀ p (t : Fin L), invMap p (u t) = p.1 t := fun p t ↦ by
        have hi : u t ∈ C := (hmem_C_iff _).mpr (Or.inl ⟨t, rfl⟩)
        have hu_t : ∃ s, u t = u s := ⟨t, rfl⟩
        have hch : Classical.choose hu_t = t := hu_inj (Classical.choose_spec hu_t).symm
        simp only [invMap, dite_eq_left hi, dite_eq_left hu_t, hch]
      have hinvMap_w : ∀ p (t : Fin L),
          invMap p (w t) = p.1 ⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ := fun p t ↦ by
        have hi : w t ∈ C := (hmem_C_iff _).mpr (Or.inr ⟨t, rfl⟩)
        have hnot_u : ¬ ∃ q, w t = u q := fun ⟨q, hq⟩ ↦ huw_ne q t hq.symm
        have hch : Classical.choose ((hmem_C_iff (w t)).mp hi |>.resolve_left hnot_u) = t :=
          hw_inj (Classical.choose_spec ((hmem_C_iff (w t)).mp hi |>.resolve_left hnot_u)).symm
        simp only [invMap, dite_eq_left hi, dite_eq_right hnot_u, hch]
      have hinvMap_D : ∀ p (i : Fin (2 * k)) (hi : i ∉ C),
          invMap p i = p.2.1 (eD.symm ⟨i, Finset.mem_compl.mpr hi⟩) := fun p i hi ↦ by
        simp only [invMap, dite_eq_right hi]
      let factorEquiv :
          { g : Fin (2 * k) → Fin m // ∀ i, g (τ i) = g i } ≃
            (Fin L → Fin m) ×
              { g' : Fin (2 * (k - L)) → Fin m // ∀ j, g' (τ' j) = g' j } :=
        { toFun := fun f ↦ (fun t ↦ f.1 (u t), ⟨fun j ↦ f.1 (eD j).1, fun j ↦ by
            dsimp only
            have h := f.2 (eD j).1
            have heD : (eD (τ' j)).1 = τ (eD j).1 := by simp [τ']
            rw [heD, h]⟩)
          invFun := fun p ↦ ⟨invMap p, fun i ↦ by
            by_cases hi : i ∈ C
            · rcases (hmem_C_iff i).mp hi with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · rw [hτ_u, hinvMap_w, hinvMap_u]
                exact congrArg p.1 (Fin.ext (hmod_pred_succ t))
              · rw [hτ_w, hinvMap_u, hinvMap_w]
            · have hτi : τ i ∉ C := fun h ↦ hi ((hτ_mem_C i).mpr h)
              rw [hinvMap_D p (τ i) hτi, hinvMap_D p i hi]
              have hτ'_apply : eD.symm ⟨τ i, Finset.mem_compl.mpr hτi⟩ =
                  τ' (eD.symm ⟨i, Finset.mem_compl.mpr hi⟩) := by simp [τ']
              rw [hτ'_apply, p.2.2]⟩
          left_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by
            dsimp only
            by_cases hi : i ∈ C
            · rcases (hmem_C_iff i).mp hi with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · exact hinvMap_u _ t
              · rw [hinvMap_w]; dsimp only; rw [← hτ_w t, f.2]
            · rw [hinvMap_D _ i hi]; dsimp only; simp
          right_inv := fun p ↦ Prod.ext
            (funext fun t ↦ hinvMap_u p t)
            (Subtype.ext <| funext fun j ↦ by
              dsimp only
              have hj : (eD j).1 ∉ C := Finset.mem_compl.mp (eD j).2
              rw [hinvMap_D p (eD j).1 hj]; simp) }
      have hprod_split : ∀ f : { g : Fin (2 * k) → Fin m // ∀ i, g (τ i) = g i },
          (∏ r : Fin k, (H r : Matrix (Fin m) (Fin m) ℝ) (f.1 ⟨2 * r.1, by omega⟩)
            (f.1 ⟨2 * r.1 + 1, by omega⟩)) =
          (∏ t : Fin L, (H (rCyc t) : Matrix (Fin m) (Fin m) ℝ) ((factorEquiv f).1 t)
            ((factorEquiv f).1 ⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩)) *
          (∏ j : Fin (k - L), (H (eRk j).1 : Matrix (Fin m) (Fin m) ℝ)
            ((factorEquiv f).2.1 ⟨2 * j.1, by omega⟩)
            ((factorEquiv f).2.1 ⟨2 * j.1 + 1, by omega⟩)) := fun f ↦ by
        let G (r : Fin k) : ℝ :=
          (H r : Matrix (Fin m) (Fin m) ℝ) (f.1 ⟨2 * r.1, by omega⟩) (f.1 ⟨2 * r.1 + 1, by omega⟩)
        change ∏ r : Fin k, G r = _
        have hpi : (∏ r : Fin k, G r) =
            ∏ i : Fin (L + (k - L)), G (π (Fin.cast (Nat.add_sub_of_le hL_le) i)) :=
          (Equiv.prod_comp π G).symm.trans
            (Equiv.prod_comp (finCongr (Nat.add_sub_of_le hL_le)) (fun i ↦ G (π i))).symm
        rw [hpi, Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          simp only [G]
          have hπt : π (Fin.cast (Nat.add_sub_of_le hL_le) (Fin.castAdd (k - L) t)) = rCyc t :=
            hπ_left t
          rw [hπt]
          have hfw : f.1 (w t) = f.1 (u ⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩) := by
            rw [← hτ_w t, f.2]
          change _ = (H (rCyc t) : Matrix (Fin m) (Fin m) ℝ) (f.1 (u t))
            (f.1 (u ⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩))
          rw [← hfw]
          by_cases hm : (u t).1 % 2 = 0
          · have h0 : (⟨2 * (rCyc t).1, by omega⟩ : Fin (2 * k)) = u t :=
              Fin.ext (by simp [rCyc]; omega)
            have h1 : (⟨2 * (rCyc t).1 + 1, by omega⟩ : Fin (2 * k)) = w t :=
              Fin.ext (by simp [rCyc, w, τ₁, pairSwap]; omega)
            rw [h0, h1]
          · have h1 : (⟨2 * (rCyc t).1 + 1, by omega⟩ : Fin (2 * k)) = u t :=
              Fin.ext (by simp [rCyc]; omega)
            have h0 : (⟨2 * (rCyc t).1, by omega⟩ : Fin (2 * k)) = w t :=
              Fin.ext (by simp [rCyc, w, τ₁, pairSwap]; omega)
            rw [h0, h1, selfAdjoint.coe_apply_comm (H (rCyc t))]
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [G]
          have hπj : π (Fin.cast (Nat.add_sub_of_le hL_le) (Fin.natAdd L j)) = (eRk j).1 :=
            hπ_right j
          rw [hπj]
          have he0 : (eD ⟨2 * j.1, by omega⟩).1 = ⟨2 * (eRk j).1.1, by omega⟩ := by ext; simp [eD]
          have he1 : (eD ⟨2 * j.1 + 1, by omega⟩).1 = ⟨2 * (eRk j).1.1 + 1, by omega⟩ := by
            have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
            have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
            ext; simp [eD, hdiv, hmod]
          change _ = (H (eRk j).1 : Matrix (Fin m) (Fin m) ℝ)
            (f.1 (eD ⟨2 * j.1, by omega⟩).1) (f.1 (eD ⟨2 * j.1 + 1, by omega⟩).1)
          rw [he0, he1]
      rw [matchSum]; simp_rw [hprod_split]
      rw [Fintype.sum_equiv factorEquiv
        (fun f ↦
          (∏ t : Fin L, (H (rCyc t) : Matrix (Fin m) (Fin m) ℝ) ((factorEquiv f).1 t)
            ((factorEquiv f).1 ⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩)) *
          (∏ j : Fin (k - L), (H (eRk j).1 : Matrix (Fin m) (Fin m) ℝ)
            ((factorEquiv f).2.1 ⟨2 * j.1, by omega⟩)
            ((factorEquiv f).2.1 ⟨2 * j.1 + 1, by omega⟩)))
        (fun p ↦
          (∏ t : Fin L, (H (rCyc t) : Matrix (Fin m) (Fin m) ℝ) (p.1 t)
            (p.1 ⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩)) *
          (∏ j : Fin (k - L), (H (eRk j).1 : Matrix (Fin m) (Fin m) ℝ)
            (p.2.1 ⟨2 * j.1, by omega⟩) (p.2.1 ⟨2 * j.1 + 1, by omega⟩)))
        (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← trace_ofFn_eq_sum_cycle m hL_pos (fun t ↦ (H (rCyc t) : Matrix (Fin m) (Fin m) ℝ))]
      change _ * matchSum m (k - L) τ' (fun j ↦ H (eRk j).1) = _
      rw [ih_eq (fun j ↦ H (eRk j).1)]
      simp only [blockTraceProd]
      congr 1
      · congr 3; funext t
        have hperm : (π_rem.trans π)
            (Fin.cast (by simp [hsum']; omega : (L :: Ls').sum = k) (Fin.castAdd Ls'.sum t)) =
            rCyc t := by
          simp only [Equiv.trans_apply, π_rem, finCongr_apply]
          have hc : Fin.cast (Nat.add_sub_of_le hL_le).symm
              (Fin.cast (by simp [hsum']; omega : (L :: Ls').sum = k) (Fin.castAdd Ls'.sum t)) =
              Fin.castAdd (k - L) t := Fin.ext rfl
          rw [hc, finSumFinEquiv_symm_apply_castAdd, Equiv.Perm.sumCongr_apply, Sum.map_inl,
            Equiv.Perm.one_apply, finSumFinEquiv_apply_left]
          exact hπ_left t
        exact congrArg (fun r ↦ (H r : Matrix (Fin m) (Fin m) ℝ)) hperm.symm
      · congr 1; funext t
        have hperm : (π_rem.trans π)
            (Fin.cast (by simp [hsum']; omega : (L :: Ls').sum = k) (Fin.natAdd L t)) =
            (eRk (π' (Fin.cast hsum' t))).1 := by
          simp only [Equiv.trans_apply, π_rem, finCongr_apply]
          have hc : Fin.cast (Nat.add_sub_of_le hL_le).symm
              (Fin.cast (by simp [hsum']; omega : (L :: Ls').sum = k) (Fin.natAdd L t)) =
              Fin.natAdd L (Fin.cast hsum' t) := Fin.ext rfl
          rw [hc, finSumFinEquiv_symm_apply_natAdd, Equiv.Perm.sumCongr_apply, Sum.map_inr,
            finSumFinEquiv_apply_right]
          exact hπ_right (π' (Fin.cast hsum' t))
        exact congrArg H hperm.symm

/-! ### 2. Generation of `O(m, ℝ)`-Invariant Alternating Forms -/

private lemma symIdForm_pow_trace_mem_adjoin (m r : ℕ) :
    ((symIdForm m) ^ r).trace ∈ Algebra.adjoin ℝ
      { x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) |
        ∃ j : ℕ, 2 * j + 1 ≤ m ∧ x = ((symIdForm m) ^ (4 * j + 1)).trace } := by
  by_cases hr0 : r = 0
  · subst hr0; rw [pow_zero]
    have htr1 : (1 : Matrix (Fin m) (Fin m)
        (AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)))).trace =
        algebraMap ℝ _ (m : ℝ) := by simp [Matrix.trace]
    rw [htr1]; exact Subalgebra.algebraMap_mem _ _
  · by_cases hpar : r % 2 = 0
    · have heq : r = 2 * (r / 2) := by omega
      rw [heq, ← of_symTraceForm, symTraceForm_two_mul m (by omega), map_zero]
      exact Subalgebra.zero_mem _
    · by_cases hmod4 : r % 4 = 1
      · let j := r / 4
        have hr : r = 4 * j + 1 := by omega
        rw [hr]
        by_cases hjm : 2 * j + 1 ≤ m
        · exact Algebra.subset_adjoin ⟨j, hjm, rfl⟩
        · rw [← of_symTraceForm, symTraceForm_four_mul_add_one_of_lt (by omega), map_zero]
          exact Subalgebra.zero_mem _
      · have hr : r = 4 * (r / 4) + 3 := by omega
        rw [hr, ← of_symTraceForm, symTraceForm_four_mul_add_three, map_zero]
        exact Subalgebra.zero_mem _

private def altCongrLinearMap (m : ℕ) (g : Matrix.orthogonalGroup (Fin m) ℝ) :
    AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) →ₗ[ℝ]
      AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
  let E := selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)
  let L : E →L[ℝ] E :=
    (Matrix.symmetricCongruenceLinearMap (g : Matrix (Fin m) (Fin m) ℝ)ᵀ).toContinuousLinearMap
  DirectSum.toModule ℝ ℕ (AltAlgebra E) fun n ↦
    { toFun := fun η ↦ AltAlgebra.of n (η.compContinuousLinearMap L)
      map_add' := fun _ _ ↦ by rw [← map_add]; congr 1
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, ← map_smul]; congr 1 }

private lemma altCongrLinearMap_of (m : ℕ) (g : Matrix.orthogonalGroup (Fin m) ℝ) (n : ℕ)
    (η : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    altCongrLinearMap m g (AltAlgebra.of n η) =
      AltAlgebra.of n (η.compContinuousLinearMap
        (Matrix.symmetricCongruenceLinearMap
          (g : Matrix (Fin m) (Fin m) ℝ)ᵀ).toContinuousLinearMap) := by
  let E := selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)
  change DirectSum.toModule ℝ ℕ (AltAlgebra E) _
    (DirectSum.lof ℝ ℕ (fun i ↦ E [⋀^Fin i]→L[ℝ] ℝ) n η) = _
  simp [DirectSum.toModule_lof]

private def altCongrAlgHom (m : ℕ) (g : Matrix.orthogonalGroup (Fin m) ℝ) :
    AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) →ₐ[ℝ]
      AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
  AlgHom.ofLinearMap (altCongrLinearMap m g)
    (by rw [AltAlgebra.one_eq_of_zero, altCongrLinearMap_of]; congr 1)
    (fun a b ↦ by
      refine alt_ind (motive := fun a ↦ altCongrLinearMap m g (a * b) =
          altCongrLinearMap m g a * altCongrLinearMap m g b) a (by simp) (fun n₁ η₁ ↦ ?_)
        (fun _ _ ha₁ ha₂ ↦ by simp only [add_mul, map_add, ha₁, ha₂])
      refine alt_ind (motive := fun b ↦ altCongrLinearMap m g (AltAlgebra.of n₁ η₁ * b) =
          altCongrLinearMap m g (AltAlgebra.of n₁ η₁) * altCongrLinearMap m g b)
        b (by simp) (fun n₂ η₂ ↦ ?_)
        (fun _ _ hb₁ hb₂ ↦ by simp only [mul_add, map_add, hb₁, hb₂])
      rw [AltAlgebra.of_mul_of, altCongrLinearMap_of, altCongrLinearMap_of, altCongrLinearMap_of,
        AltAlgebra.of_mul_of]
      congr 1; ext v
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.wedge_def,
        ContinuousAlternatingMap.pairedWedge_apply, ContinuousAlternatingMap.pairedWedge_apply]
      congr 1)

private lemma altCongrAlgHom_of (m : ℕ) (g : Matrix.orthogonalGroup (Fin m) ℝ) (n : ℕ)
    (η : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    altCongrAlgHom m g (AltAlgebra.of n η) =
      AltAlgebra.of n (η.compContinuousLinearMap
        (Matrix.symmetricCongruenceLinearMap
          (g : Matrix (Fin m) (Fin m) ℝ)ᵀ).toContinuousLinearMap) :=
  altCongrLinearMap_of m g n η

private lemma orthogonalGroup_invariant_of_mem_adjoin_symTraceForm {m : ℕ} (k : ℕ)
    {x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))}
    (hx : x ∈ Algebra.adjoin ℝ
      { y : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) |
        ∃ j : ℕ, 2 * j + 1 ≤ m ∧ y = ((symIdForm m) ^ (4 * j + 1)).trace })
    (g : Matrix.orthogonalGroup (Fin m) ℝ) :
    (AltAlgebra.proj k x).compContinuousLinearMap
        (Matrix.symmetricCongruenceLinearMap
          (g : Matrix (Fin m) (Fin m) ℝ)ᵀ).toContinuousLinearMap =
      AltAlgebra.proj k x := by
  let L := (Matrix.symmetricCongruenceLinearMap
    (g : Matrix (Fin m) (Fin m) ℝ)ᵀ).toContinuousLinearMap
  have hfix : altCongrAlgHom m g x = x := by
    refine Algebra.adjoin_induction ?_ (fun c ↦ AlgHom.commutes (altCongrAlgHom m g) c)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb])
      (fun a b _ _ ha hb ↦ by rw [map_mul, ha, hb]) hx
    rintro y ⟨j, _, rfl⟩
    rw [← of_symTraceForm, altCongrAlgHom_of, symTraceForm_comp_orthogonalGroup]
  have hproj : ∀ y,
      AltAlgebra.proj k (altCongrAlgHom m g y) = (AltAlgebra.proj k y).compContinuousLinearMap L :=
    fun y ↦ alt_ind (motive := fun y ↦
        AltAlgebra.proj k (altCongrAlgHom m g y) = (AltAlgebra.proj k y).compContinuousLinearMap L)
      y (by simp only [map_zero]; ext; rfl)
      (fun n η ↦ by
        rw [altCongrAlgHom_of]
        by_cases hkn : k = n
        · subst hkn; simp [L]
        · simp only [AltAlgebra.proj_of_ne hkn]; ext; rfl)
      (fun _ _ hy₁ hy₂ ↦ by rw [map_add, map_add, hy₁, hy₂]; ext; rfl)
  simpa [hfix] using (hproj x).symm

/-- **Trace-form generation of `O(m, ℝ)`-invariant alternating forms on symmetric matrices**:
for a continuous alternating `k`-form `ω` on `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)`,
`AltAlgebra.of k ω` lies in the `ℝ`-subalgebra generated by `((symIdForm m) ^ (4 * j + 1)).trace`
for `2 * j + 1 ≤ m` if and only if `ω` is invariant under orthogonal congruence `H ↦ gᵀ * H * g`
for all `g ∈ O(m, ℝ)`. -/
theorem of_mem_adjoin_symTraceForm_iff_orthogonalGroup_invariant (m k : ℕ)
    (ω : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    AltAlgebra.of k ω ∈ Algebra.adjoin ℝ
        { x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) |
          ∃ j : ℕ, 2 * j + 1 ≤ m ∧ x = ((symIdForm m) ^ (4 * j + 1)).trace } ↔
      ∀ g : Matrix.orthogonalGroup (Fin m) ℝ,
        ω.compContinuousLinearMap
            (Matrix.symmetricCongruenceLinearMap
              (g : Matrix (Fin m) (Fin m) ℝ)ᵀ).toContinuousLinearMap = ω := by
  classical
  refine ⟨fun hmem g ↦ by
    simpa using orthogonalGroup_invariant_of_mem_adjoin_symTraceForm k hmem g, fun hinv ↦ ?_⟩
  let S := Algebra.adjoin ℝ
    { x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) |
      ∃ j : ℕ, 2 * j + 1 ≤ m ∧ x = ((symIdForm m) ^ (4 * j + 1)).trace }
  have hpull_inv : ∀ (g : Matrix.orthogonalGroup (Fin m) ℝ) (v : Fin (2 * k) → Fin m → ℝ),
      symOuterPullback ω (fun i ↦ (g : Matrix (Fin m) (Fin m) ℝ) *ᵥ v i) =
        symOuterPullback ω v := fun g v ↦ by
    have hcongr : ∀ u w : Fin m → ℝ,
        symOuter ((g : Matrix (Fin m) (Fin m) ℝ) *ᵥ u) ((g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w) =
          Matrix.symmetricCongruenceLinearMap (g⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ).1ᵀ
            (symOuter u w) := fun u w ↦ by
      have hg : (g⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ).1ᵀ = (g : Matrix (Fin m) (Fin m) ℝ) := by
        have hgi : (g⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ).1 =
            (g : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
          have h1 : (g⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ).1 * (g : Matrix (Fin m) (Fin m) ℝ) =
              1 := by simp
          have h2 : (g : Matrix (Fin m) (Fin m) ℝ) * (g : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := g.2.2
          rw [← mul_one (g⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ).1, ← h2, ← Matrix.mul_assoc, h1,
            one_mul]
        rw [hgi, Matrix.transpose_transpose]
      rw [hg, symOuter_congr]
    simp only [symOuterPullback, MultilinearMap.coe_mk, hcongr]
    exact congrArg (fun η ↦ η fun r ↦ symOuter (v ⟨2 * r.1, by omega⟩)
      (v ⟨2 * r.1 + 1, by omega⟩)) (hinv g⁻¹)
  have hmem_span : symOuterPullback ω ∈ Submodule.span ℝ (Set.range (pairingMultilinear m k)) :=
    (multilinearMap_mem_span_pairingMultilinear_iff m k (symOuterPullback ω)).mpr hpull_inv
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_span
  have hω_eval : ∀ H : Fin k → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      ω H = (1 / 2 : ℝ) ^ k * ∑ σ ∈ c.support, c σ * matchSum m k (σ * pairSwap k * σ⁻¹) H := by
    intro H
    let M := ω.toAlternatingMap.toMultilinearMap
    have hH : H = fun r ↦ (1 / 2 : ℝ) • ∑ p : Fin m × Fin m,
        ((H r : Matrix (Fin m) (Fin m) ℝ) p.1 p.2) • symOuter (Pi.single p.1 1) (Pi.single p.2 1) :=
      funext fun r ↦ eq_half_sum_symOuter (H r)
    change M H = _
    conv_lhs => rw [hH]
    rw [M.map_smul_univ (fun _ ↦ (1 / 2 : ℝ)), Finset.prod_const, Finset.card_fin, smul_eq_mul]
    congr 1; rw [M.map_sum_finset]
    have hterm : ∀ p : Fin k → Fin m × Fin m,
        M (fun r ↦ ((H r : Matrix (Fin m) (Fin m) ℝ) (p r).1 (p r).2) •
              symOuter (Pi.single (p r).1 1) (Pi.single (p r).2 1)) =
          (∏ r : Fin k, (H r : Matrix (Fin m) (Fin m) ℝ) (p r).1 (p r).2) *
            ∑ σ ∈ c.support, c σ * pairingMultilinear m k σ (fun i ↦
              Pi.single (if i.1 % 2 = 0 then (p ⟨i.1 / 2, by omega⟩).1
                else (p ⟨i.1 / 2, by omega⟩).2) (1 : ℝ)) := fun p ↦ by
      rw [M.map_smul_univ, smul_eq_mul]; congr 1
      have hpull_eq : M (fun r ↦ symOuter (Pi.single (p r).1 1) (Pi.single (p r).2 1)) =
          symOuterPullback ω (fun i ↦
            Pi.single (if i.1 % 2 = 0 then (p ⟨i.1 / 2, by omega⟩).1
              else (p ⟨i.1 / 2, by omega⟩).2) (1 : ℝ)) := by
        simp only [M, symOuterPullback, MultilinearMap.coe_mk]
        change ω _ = ω _; congr 1; funext r
        have h0 : (2 * r.1) % 2 = 0 := by omega
        have h1 : (2 * r.1 + 1) % 2 = 1 := by omega
        have hd0 : (2 * r.1) / 2 = r.1 := by omega
        have hd1 : (2 * r.1 + 1) / 2 = r.1 := by omega
        simp [h0, h1, hd0, hd1]
      rw [hpull_eq, ← hc, Finsupp.sum, sum_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [smul_eq_mul]
    simp only [Fintype.piFinset_univ]; simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp_rw [← mul_assoc, mul_comm _ (c σ), mul_assoc]
    rw [← Finset.mul_sum, sum_pairing_eq_matchSum, mul_assoc]
  have hτ_props : ∀ σ : Equiv.Perm (Fin (2 * k)),
      (∀ i, (σ * pairSwap k * σ⁻¹) ((σ * pairSwap k * σ⁻¹) i) = i) ∧
      (∀ i, (σ * pairSwap k * σ⁻¹) i ≠ i) := fun σ ↦ by
    refine ⟨fun i ↦ ?_, fun i h ↦ ?_⟩
    · simp only [Equiv.Perm.mul_apply]
      have hinv : σ⁻¹ (σ (pairSwap k (σ⁻¹ i))) = pairSwap k (σ⁻¹ i) := σ.symm_apply_apply _
      have hps : pairSwap k (pairSwap k (σ⁻¹ i)) = σ⁻¹ i := (pairSwap k).left_inv (σ⁻¹ i)
      rw [hinv, hps]; exact σ.apply_symm_apply i
    · simp only [Equiv.Perm.mul_apply] at h
      have h' : pairSwap k (σ⁻¹ i) = σ⁻¹ i := σ.injective (by simpa using h)
      have hv := congrArg Fin.val h'; simp [pairSwap] at hv; omega
  choose Ls π hsum hmatch using fun σ : Equiv.Perm (Fin (2 * k)) ↦
    matchSum_eq_blockTraceProd m k (σ * pairSwap k * σ⁻¹) (hτ_props σ).1 (hτ_props σ).2
  have hprod_mem_S : ∀ σ : Equiv.Perm (Fin (2 * k)),
      ((Ls σ).map fun L ↦ ((symIdForm m) ^ L).trace).prod ∈ S := fun σ ↦
    Subalgebra.list_prod_mem S fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨L, _, rfl⟩
      exact symIdForm_pow_trace_mem_adjoin m L
  have hprod_homog : ∀ σ : Equiv.Perm (Fin (2 * k)),
      ((Ls σ).map fun L ↦ ((symIdForm m) ^ L).trace).prod =
        AltAlgebra.of k (AltAlgebra.proj k
          (((Ls σ).map fun L ↦ ((symIdForm m) ^ L).trace).prod)) := fun σ ↦ by
    have h := list_prod_symIdForm_trace_homog m (Ls σ)
    rwa [hsum σ] at h
  have halt_ω : (k.factorial : ℝ) • ω =
      (1 / 2 : ℝ) ^ k • ∑ σ ∈ c.support,
        (c σ * (Equiv.Perm.sign (π σ) : ℝ)) •
          AltAlgebra.proj k (((Ls σ).map fun L ↦ ((symIdForm m) ^ L).trace).prod) := by
    ext H
    have hlhs : ((k.factorial : ℝ) • ω) H =
        ∑ ρ : Equiv.Perm (Fin k), Equiv.Perm.sign ρ • ω (H ∘ ρ) := by
      have h1 : ∀ ρ : Equiv.Perm (Fin k), Equiv.Perm.sign ρ • ω (H ∘ ρ) = ω H := fun ρ ↦ by
        have h : ω (H ∘ ρ) = Equiv.Perm.sign ρ • ω H := ω.map_perm H ρ
        rw [h, smul_smul, Int.units_mul_self, one_smul]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ContinuousAlternatingMap.smul_apply, nsmul_eq_mul, smul_eq_mul]
    rw [hlhs]
    have hstep : ∀ ρ : Equiv.Perm (Fin k),
        Equiv.Perm.sign ρ • ω (H ∘ ρ) =
          (1 / 2 : ℝ) ^ k * ∑ σ ∈ c.support,
            c σ * ((Equiv.Perm.sign ρ : ℝ) *
              blockTraceProd m (Ls σ) ((H ∘ ρ) ∘ π σ ∘ Fin.cast (hsum σ))) := fun ρ ↦ by
      rw [hω_eval (H ∘ ρ), Units.smul_def, zsmul_eq_mul]
      simp_rw [hmatch _ (H ∘ ρ)]
      rw [← mul_assoc, mul_comm _ ((1 / 2 : ℝ) ^ k), mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun σ _ ↦ by ring
    simp_rw [hstep, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_sum, mul_assoc]; congr 1
    let castEquiv : Fin (Ls σ).sum ≃ Fin k := finCongr (hsum σ)
    let permConj : Equiv.Perm (Fin (Ls σ).sum) ≃ Equiv.Perm (Fin k) :=
      { toFun := fun ρ' ↦ (Equiv.permCongr castEquiv ρ') * (π σ)⁻¹
        invFun := fun ρ ↦ Equiv.permCongr castEquiv.symm (ρ * π σ)
        left_inv := fun ρ' ↦ by ext i; simp [Equiv.permCongr_apply]
        right_inv := fun ρ ↦ by ext i; simp [Equiv.permCongr_apply] }
    have hcast_proj :
        AltAlgebra.proj (Ls σ).sum (((Ls σ).map fun L ↦ ((symIdForm m) ^ L).trace).prod)
          (H ∘ Fin.cast (hsum σ)) =
        AltAlgebra.proj k (((Ls σ).map fun L ↦ ((symIdForm m) ^ L).trace).prod) H := by
      have hgen : ∀ (s : ℕ) (hs : s = k)
          (x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))),
          AltAlgebra.proj s x (H ∘ Fin.cast hs) = AltAlgebra.proj k x H := by
        rintro s rfl x; rfl
      exact hgen (Ls σ).sum (hsum σ) _
    rw [← hcast_proj, ← alternatize_blockTraceProd m (Ls σ) (H ∘ Fin.cast (hsum σ)),
      Finset.mul_sum]
    symm; refine Fintype.sum_equiv permConj _ _ fun ρ' ↦ ?_
    have hsign : (↑↑(Equiv.Perm.sign (permConj ρ')) : ℝ) =
        (Equiv.Perm.sign (π σ) : ℝ) * (Equiv.Perm.sign ρ' : ℝ) := by
      simp only [permConj, Equiv.coe_fn_mk, map_mul, map_inv, Equiv.Perm.sign_permCongr,
        Int.units_inv_eq_self]
      push_cast; ring
    have hcomp : ((H ∘ permConj ρ') ∘ π σ ∘ Fin.cast (hsum σ)) =
        (H ∘ Fin.cast (hsum σ)) ∘ ρ' := by
      funext t
      simp only [Function.comp_apply, permConj, Equiv.coe_fn_mk, Equiv.Perm.mul_apply,
        Equiv.permCongr_apply, castEquiv, finCongr_apply, finCongr_symm]
      have hpinv : (π σ)⁻¹ (π σ (Fin.cast (hsum σ) t)) = Fin.cast (hsum σ) t :=
        (π σ).symm_apply_apply _
      have hcast : Fin.cast (hsum σ).symm (Fin.cast (hsum σ) t) = t := Fin.ext rfl
      rw [hpinv, hcast]
    rw [hsign, hcomp, Units.smul_def, zsmul_eq_mul]; ring
  have hof_eq : AltAlgebra.of k ω =
      ((k.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ k) • ∑ σ ∈ c.support,
        (c σ * (Equiv.Perm.sign (π σ) : ℝ)) •
          (((Ls σ).map fun L ↦ ((symIdForm m) ^ L).trace).prod) := by
    have h1 := congrArg (AltAlgebra.of k) halt_ω
    rw [map_smul, map_smul, map_sum] at h1
    have h2 : AltAlgebra.of k ω = (k.factorial : ℝ)⁻¹ • ((k.factorial : ℝ) • AltAlgebra.of k ω) :=
      (inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) _).symm
    rw [h2, h1, smul_smul]; congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, ← hprod_homog σ]
  rw [hof_eq]
  exact Subalgebra.smul_mem S (Subalgebra.sum_mem S fun σ _ ↦
    Subalgebra.smul_mem S (hprod_mem_S σ) _) _

/-- One-way form of `Matrix.of_mem_adjoin_symTraceForm_iff_orthogonalGroup_invariant`. -/
theorem of_mem_adjoin_symTraceForm_of_orthogonalGroup_invariant {m k : ℕ}
    {ω : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (hinv : ∀ g : Matrix.orthogonalGroup (Fin m) ℝ,
      ω.compContinuousLinearMap
        (Matrix.symmetricCongruenceLinearMap
          (g : Matrix (Fin m) (Fin m) ℝ)ᵀ).toContinuousLinearMap = ω) :
    AltAlgebra.of k ω ∈ Algebra.adjoin ℝ
      { x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) |
        ∃ j : ℕ, 2 * j + 1 ≤ m ∧ x = ((symIdForm m) ^ (4 * j + 1)).trace } :=
  (of_mem_adjoin_symTraceForm_iff_orthogonalGroup_invariant m k ω).mpr hinv

/-! ### 3. Horizontal Specialization and Top-Degree 1-Dimensionality -/

private lemma eq_zero_of_self_eq_neg_alt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : AltAlgebra E} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    conv_lhs => arg 2; rw [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma neg_smul_alt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : AltAlgebra E) : (-c) • x = -(c • x) := by
  have h : (-c) • x + c • x = 0 := by rw [← add_smul, neg_add_cancel, zero_smul]
  exact eq_neg_of_add_eq_zero_left h

private lemma neg_one_smul_alt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : AltAlgebra E) : (-1 : ℝ) • x = -x := by
  rw [neg_smul_alt (1 : ℝ) x, one_smul]

private lemma paritySign_mem_adjoin_odd {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Set (AltAlgebra E)}
    (hG : ∀ g ∈ G, AltAlgebra.paritySign g = -g)
    {x : AltAlgebra E} (hx : x ∈ Algebra.adjoin ℝ G) :
    AltAlgebra.paritySign x ∈ Algebra.adjoin ℝ G := by
  refine Algebra.adjoin_induction (fun g hg ↦ ?_)
    (fun c ↦ by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Subalgebra.add_mem _ ha hb)
    (fun a b _ _ ha hb ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ ha hb) hx
  rw [hG g hg]; exact Subalgebra.neg_mem _ (Algebra.subset_adjoin hg)

private lemma interiorProd_eq_zero_of_mem_adjoin_horizontal {m : ℕ}
    {x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))}
    (hx : x ∈ Algebra.adjoin ℝ
      { y : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) |
        ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ m ∧ y = ((symIdForm m) ^ (4 * j + 1)).trace }) :
    AltAlgebra.interiorProd (symOne m) x = 0 := by
  refine Algebra.adjoin_induction ?_
    (fun c ↦ AltAlgebra.interiorProd_algebraMap (symOne m) c)
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun a b _ _ ha hb ↦ by rw [AltAlgebra.interiorProd_mul, ha, hb, zero_mul, mul_zero, add_zero])
    hx
  rintro y ⟨j, hj1, _, rfl⟩
  rw [← of_symTraceForm]
  exact interiorProd_symOne_of_symTraceForm_four_mul_add_one m hj1

/-- **`I_m`-horizontal `O(m, ℝ)`-invariant alternating forms** (`1 ≤ m`): an `O(m, ℝ)`-invariant
continuous alternating `k`-form `ω` on `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)` lies
in the `ℝ`-subalgebra generated by `((symIdForm m) ^ (4 * j + 1)).trace` with `1 ≤ j` and
`2 * j + 1 ≤ m` if and only if its interior product with `symOne m` vanishes. -/
theorem of_mem_adjoin_symTraceForm_horizontal_iff {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (ω : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    AltAlgebra.of k ω ∈ Algebra.adjoin ℝ
        { x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) |
          ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ m ∧ x = ((symIdForm m) ^ (4 * j + 1)).trace } ↔
      (∀ g : Matrix.orthogonalGroup (Fin m) ℝ,
        ω.compContinuousLinearMap
          (Matrix.symmetricCongruenceLinearMap
            (g : Matrix (Fin m) (Fin m) ℝ)ᵀ).toContinuousLinearMap = ω) ∧
      AltAlgebra.interiorProd (symOne m) (AltAlgebra.of k ω) = 0 := by
  let G₀ : Set (AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))) :=
    { x | ∃ j : ℕ, 2 * j + 1 ≤ m ∧ x = ((symIdForm m) ^ (4 * j + 1)).trace }
  let G₁ : Set (AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))) :=
    { x | ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ m ∧ x = ((symIdForm m) ^ (4 * j + 1)).trace }
  have hG₁_sub : G₁ ⊆ G₀ := fun _ ⟨j, _, hjm, hx⟩ ↦ ⟨j, hjm, hx⟩
  refine ⟨fun hmem ↦ ⟨?_, interiorProd_eq_zero_of_mem_adjoin_horizontal hmem⟩,
    fun ⟨hinv, hhor⟩ ↦ ?_⟩
  · exact (of_mem_adjoin_symTraceForm_iff_orthogonalGroup_invariant m k ω).mp
      (Algebra.adjoin_mono hG₁_sub hmem)
  · have hmem₀ : AltAlgebra.of k ω ∈ Algebra.adjoin ℝ G₀ :=
      of_mem_adjoin_symTraceForm_of_orthogonalGroup_invariant hinv
    let A₁ := Algebra.adjoin ℝ G₁
    let β₀ : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
      AltAlgebra.of 1 (symTraceForm m 1)
    have hG₁_odd : ∀ g ∈ G₁, AltAlgebra.paritySign g = -g := by
      rintro _ ⟨j, _, _, rfl⟩
      rw [← of_symTraceForm, AltAlgebra.paritySign_of]
      have hp : (-1 : ℝ) ^ (4 * j + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [hp, neg_one_smul_alt]
    have hcomm_β₀ : ∀ a : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)),
        a * β₀ = β₀ * AltAlgebra.paritySign a := fun a ↦
      alt_ind (motive := fun a ↦ a * β₀ = β₀ * AltAlgebra.paritySign a) a (by simp)
        (fun d φ ↦ by
          rw [AltAlgebra.paritySign_of, mul_smul_comm]
          simpa [β₀] using AltAlgebra.of_mul_comm φ (symTraceForm m 1))
        (fun a₁ a₂ ha₁ ha₂ ↦ by rw [add_mul, map_add, mul_add, ha₁, ha₂])
    have hβ₀_sq : β₀ * β₀ = 0 := by
      have h := AltAlgebra.of_mul_comm (symTraceForm m 1) (symTraceForm m 1)
      rw [mul_one, pow_one, neg_one_smul_alt] at h
      exact eq_zero_of_self_eq_neg_alt h
    let M : Subalgebra ℝ (AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))) :=
      { carrier := { x | ∃ a ∈ A₁, ∃ b ∈ A₁, x = a + β₀ * b }
        mul_mem' := by
          rintro x y ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂, A₁.mul_mem ha₁ ha₂,
            AltAlgebra.paritySign a₁ * b₂ + b₁ * a₂,
            A₁.add_mem (A₁.mul_mem (paritySign_mem_adjoin_odd hG₁_odd ha₁) hb₂)
              (A₁.mul_mem hb₁ ha₂), ?_⟩
          have hb₁a₂ : (β₀ * b₁) * a₂ = β₀ * (b₁ * a₂) := mul_assoc _ _ _
          have ha₁b₂ : a₁ * (β₀ * b₂) = β₀ * (AltAlgebra.paritySign a₁ * b₂) := by
            rw [← mul_assoc, hcomm_β₀ a₁, mul_assoc]
          have hbb : (β₀ * b₁) * (β₀ * b₂) = 0 := by
            rw [← mul_assoc, mul_assoc β₀ b₁ β₀, hcomm_β₀ b₁, ← mul_assoc β₀ β₀, hβ₀_sq,
              zero_mul, zero_mul]
          calc (a₁ + β₀ * b₁) * (a₂ + β₀ * b₂)
              = a₁ * a₂ + a₁ * (β₀ * b₂) + (β₀ * b₁) * a₂ + (β₀ * b₁) * (β₀ * b₂) := by
                noncomm_ring
            _ = a₁ * a₂ + β₀ * (AltAlgebra.paritySign a₁ * b₂ + b₁ * a₂) := by
                rw [ha₁b₂, hb₁a₂, hbb, add_zero, mul_add, add_assoc]
        one_mem' := ⟨1, A₁.one_mem, 0, A₁.zero_mem, by simp⟩
        add_mem' := by
          rintro x y ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ + a₂, A₁.add_mem ha₁ ha₂, b₁ + b₂, A₁.add_mem hb₁ hb₂, by noncomm_ring⟩
        zero_mem' := ⟨0, A₁.zero_mem, 0, A₁.zero_mem, by simp⟩
        algebraMap_mem' := fun c ↦
          ⟨algebraMap ℝ _ c, A₁.algebraMap_mem c, 0, A₁.zero_mem, by simp⟩ }
    have hG₀_le_M : Algebra.adjoin ℝ G₀ ≤ M := Algebra.adjoin_le fun g ⟨j, hjm, hg⟩ ↦ by
      subst hg
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨0, A₁.zero_mem, 1, A₁.one_mem, ?_⟩
        rw [zero_add, mul_one, show 4 * 0 + 1 = 1 from rfl, ← of_symTraceForm m 1]
      · exact ⟨((symIdForm m) ^ (4 * j + 1)).trace,
          Algebra.subset_adjoin ⟨j, by omega, hjm, rfl⟩, 0, A₁.zero_mem, by simp⟩
    obtain ⟨a, ha, b, hb, hdecomp⟩ := hG₀_le_M hmem₀
    have hι : AltAlgebra.interiorProd (symOne m) (AltAlgebra.of k ω) = (m : ℝ) • b := by
      rw [hdecomp, map_add, interiorProd_eq_zero_of_mem_adjoin_horizontal ha, zero_add,
        AltAlgebra.interiorProd_mul, interiorProd_eq_zero_of_mem_adjoin_horizontal hb, mul_zero,
        add_zero]
      change AltAlgebra.interiorProd (symOne m) (AltAlgebra.of 1 (symTraceForm m 1)) * b = _
      rw [interiorProd_symOne_of_symTraceForm_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
    rw [hhor] at hι
    have hb0 : b = 0 := (smul_eq_zero.mp hι.symm).resolve_left
      (Nat.cast_ne_zero.mpr (by omega))
    rw [hdecomp, hb0, mul_zero, add_zero]
    exact ha

/-- One-way form of `Matrix.of_mem_adjoin_symTraceForm_horizontal_iff`. -/
theorem of_mem_adjoin_symTraceForm_horizontal_of_orthogonalGroup_invariant
    {m : ℕ} (hm : 1 ≤ m) {k : ℕ}
    {ω : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (hinv : ∀ g : Matrix.orthogonalGroup (Fin m) ℝ,
      ω.compContinuousLinearMap
        (Matrix.symmetricCongruenceLinearMap
          (g : Matrix (Fin m) (Fin m) ℝ)ᵀ).toContinuousLinearMap = ω)
    (hhor : AltAlgebra.interiorProd (symOne m) (AltAlgebra.of k ω) = 0) :
    AltAlgebra.of k ω ∈ Algebra.adjoin ℝ
      { x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) |
        ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ m ∧ x = ((symIdForm m) ^ (4 * j + 1)).trace } :=
  (of_mem_adjoin_symTraceForm_horizontal_iff hm k ω).mpr ⟨hinv, hhor⟩

/-- Arithmetic sum of the odd horizontal trace degrees `4 * j + 1` for `1 ≤ j < n`:
`∑ j ∈ Finset.Ico 1 n, (4 * j + 1) = (n - 1) * (2 * n + 1)`. -/
theorem sum_four_mul_add_one_Ico {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, (4 * j + 1) = (n - 1) * (2 * n + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih (by omega),
      show 1 + d - 1 = d by omega, show (1 + d) + 1 - 1 = d + 1 by omega]; ring

private lemma list_prod_symTraceForm_homog (m : ℕ) (l : List ℕ) :
    (l.map fun j ↦ ((symIdForm m) ^ (4 * j + 1)).trace).prod =
      AltAlgebra.of (l.map fun j ↦ 4 * j + 1).sum
        (AltAlgebra.proj (l.map fun j ↦ 4 * j + 1).sum
          ((l.map fun j ↦ ((symIdForm m) ^ (4 * j + 1)).trace).prod)) := by
  have h := list_prod_symIdForm_trace_homog m (l.map fun j ↦ 4 * j + 1)
  have hmap : ((l.map fun j ↦ 4 * j + 1).map fun L ↦ ((symIdForm m) ^ L).trace) =
      l.map fun j ↦ ((symIdForm m) ^ (4 * j + 1)).trace := by
    rw [List.map_map]; rfl
  rwa [hmap] at h

private lemma adjoin_symTraceForm_Ico_le_span (n : ℕ) :
    (Algebra.adjoin ℝ
      { x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)) |
        ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ 2 * n ∧
          x = ((symIdForm (2 * n)) ^ (4 * j + 1)).trace }).toSubmodule ≤
      Submodule.span ℝ (Set.range fun s : { u : Finset ℕ // u ⊆ Finset.Ico 1 n } ↦
        ((s.1.sort (· ≤ ·)).map fun i ↦ ((symIdForm (2 * n)) ^ (4 * i + 1)).trace).prod) := by
  let β (i : ℕ) : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)) :=
    ((symIdForm (2 * n)) ^ (4 * i + 1)).trace
  let W : Submodule ℝ
      (AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ))) :=
    Submodule.span ℝ (Set.range fun s : { u : Finset ℕ // u ⊆ Finset.Ico 1 n } ↦
      ((s.1.sort (· ≤ ·)).map β).prod)
  have hanti : ∀ a b : ℕ, β a * β b = -(β b * β a) := fun a b ↦ by
    simp only [β, ← of_symTraceForm]
    rw [AltAlgebra.of_mul_comm (symTraceForm (2 * n) (4 * a + 1))
      (symTraceForm (2 * n) (4 * b + 1))]
    have hodd : (-1 : ℝ) ^ ((4 * a + 1) * (4 * b + 1)) = -1 := by
      have hmul : (4 * a + 1) * (4 * b + 1) = 2 * (8 * a * b + 2 * a + 2 * b) + 1 := by ring
      rw [hmul, pow_succ, pow_mul]; norm_num
    rw [hodd, neg_one_smul_alt]
  have hsq : ∀ a : ℕ, β a * β a = 0 := fun a ↦ eq_zero_of_self_eq_neg_alt (hanti a a)
  have hmul_mem : ∀ (j : ℕ), j ∈ Finset.Ico 1 n →
      ∀ s : { u : Finset ℕ // u ⊆ Finset.Ico 1 n },
        β j * ((s.1.sort (· ≤ ·)).map β).prod ∈ W := by
    intro j hj s
    have hlist : ∀ l : List ℕ, l.Pairwise (· ≤ ·) →
        (j ∈ l → β j * (l.map β).prod = 0) ∧
        (j ∉ l → ∃ ε : ℝ, β j * (l.map β).prod =
          ε • ((l.orderedInsert (· ≤ ·) j).map β).prod) := by
      intro l hl
      induction l with
      | nil => exact ⟨fun h ↦ absurd h List.not_mem_nil, fun _ ↦ ⟨1, by simp⟩⟩
      | cons a ls ih =>
        rw [List.pairwise_cons] at hl
        obtain ⟨ih_in, ih_out⟩ := ih hl.2
        constructor
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hls
          · simp only [List.map_cons, List.prod_cons, ← mul_assoc, hsq, zero_mul]
          · simp only [List.map_cons, List.prod_cons]
            rw [← mul_assoc, hanti j a, neg_mul, mul_assoc, ih_in hls, mul_zero, neg_zero]
        · intro hnot
          have hj_not_ls : j ∉ ls := fun h ↦ hnot (List.mem_cons.mpr (Or.inr h))
          simp only [List.map_cons, List.prod_cons, List.orderedInsert_cons]
          by_cases hja : j ≤ a
          · rw [ite_eq_left hja]; exact ⟨1, by simp⟩
          · rw [ite_eq_right hja]
            obtain ⟨ε, hε⟩ := ih_out hj_not_ls
            refine ⟨-ε, ?_⟩
            rw [← mul_assoc, hanti j a, neg_mul, mul_assoc, hε, mul_smul_comm, ← neg_smul_alt,
              List.map_cons, List.prod_cons]
    have hpai : (s.1.sort (· ≤ ·)).Pairwise (· ≤ ·) := s.1.pairwise_sort (· ≤ ·)
    by_cases hjs : j ∈ s.1
    · rw [(hlist _ hpai).1 ((Finset.mem_sort (· ≤ ·)).mpr hjs)]; exact W.zero_mem
    · obtain ⟨ε, hε⟩ := (hlist _ hpai).2 (by rwa [Finset.mem_sort (· ≤ ·)])
      have hsort_eq : (s.1.sort (· ≤ ·)).orderedInsert (· ≤ ·) j =
          (insert j s.1).sort (· ≤ ·) := by
        refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hpai.orderedInsert j _)
          ((insert j s.1).pairwise_sort (· ≤ ·)) ?_
        exact (List.perm_orderedInsert (· ≤ ·) j _).trans
          (((Finset.sort_perm_toList s.1 (· ≤ ·)).cons j).trans
            ((Finset.toList_insert hjs).symm.trans
              (Finset.sort_perm_toList (insert j s.1) (· ≤ ·)).symm))
      rw [hε, hsort_eq]
      exact W.smul_mem ε (Submodule.subset_span
        ⟨⟨insert j s.1, Finset.insert_subset_iff.mpr ⟨hj, s.2⟩⟩, rfl⟩)
  have hone_W : (1 : AltAlgebra
      (selfAdjoint.submodule ℝ (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ))) ∈ W := by
    have h := Submodule.subset_span (R := ℝ)
      (s := Set.range fun s : { u : Finset ℕ // u ⊆ Finset.Ico 1 n } ↦
        ((s.1.sort (· ≤ ·)).map β).prod)
      ⟨⟨∅, Finset.empty_subset _⟩, rfl⟩
    simpa using h
  let S_alg : Subalgebra ℝ
      (AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ))) :=
    { carrier := { x | ∀ y ∈ W, x * y ∈ W }
      mul_mem' := fun {a b} ha hb y hy ↦ by rw [mul_assoc]; exact ha _ (hb y hy)
      one_mem' := fun y hy ↦ by simpa using hy
      add_mem' := fun {a b} ha hb y hy ↦ by rw [add_mul]; exact W.add_mem (ha y hy) (hb y hy)
      zero_mem' := fun y _ ↦ by simp [W.zero_mem]
      algebraMap_mem' := fun c y hy ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact W.smul_mem c hy }
  have hadj_le : Algebra.adjoin ℝ
      { x | ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ 2 * n ∧ x = β j } ≤ S_alg :=
    Algebra.adjoin_le fun x ⟨j, hj1, hjn, hx⟩ ↦ by
      subst hx
      intro y hy
      refine Submodule.span_induction (fun z ⟨s, hs⟩ ↦ hs ▸ hmul_mem j
        (Finset.mem_Ico.mpr ⟨hj1, by omega⟩) s)
        (by simp [W.zero_mem])
        (fun a b _ _ ha hb ↦ by rw [mul_add]; exact W.add_mem ha hb)
        (fun c a _ ha ↦ by rw [mul_smul_comm]; exact W.smul_mem c ha) hy
  intro x hx
  simpa using hadj_le hx 1 hone_W

/-- **1-dimensionality in top horizontal degree `(n - 1) * (2 * n + 1)`** (`m = 2 * n`, `1 ≤ n`):
every `O(2 * n, ℝ)`-invariant, `I_{2n}`-horizontal continuous alternating `k`-form `ω` of degree
`k = (n - 1) * (2 * n + 1)` on `selfAdjoint.submodule ℝ (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)` is a
real scalar multiple of the ordered wedge product
`∏_{j = 1}^{n - 1} ((symIdForm (2 * n)) ^ (4 * j + 1)).trace`. -/
theorem exists_smul_prod_symTraceForm_top_degree {n : ℕ} (hn : 1 ≤ n)
    (ω : selfAdjoint.submodule ℝ (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
      [⋀^Fin ((n - 1) * (2 * n + 1))]→L[ℝ] ℝ)
    (hinv : ∀ g : Matrix.orthogonalGroup (Fin (2 * n)) ℝ,
      ω.compContinuousLinearMap
        (Matrix.symmetricCongruenceLinearMap
          (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)ᵀ).toContinuousLinearMap = ω)
    (hhor : AltAlgebra.interiorProd (symOne (2 * n))
      (AltAlgebra.of ((n - 1) * (2 * n + 1)) ω) = 0) :
    ∃ c : ℝ,
      AltAlgebra.of ((n - 1) * (2 * n + 1)) ω =
        c • (((Finset.Ico 1 n).sort (· ≤ ·)).map
          fun j ↦ ((symIdForm (2 * n)) ^ (4 * j + 1)).trace).prod := by
  classical
  let k := (n - 1) * (2 * n + 1)
  let β (j : ℕ) : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)) :=
    ((symIdForm (2 * n)) ^ (4 * j + 1)).trace
  have hmem_adj : AltAlgebra.of k ω ∈ Algebra.adjoin ℝ
      { x | ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ 2 * n ∧ x = β j } :=
    of_mem_adjoin_symTraceForm_horizontal_of_orthogonalGroup_invariant (by omega) hinv hhor
  have hmem_span := adjoin_symTraceForm_Ico_le_span n hmem_adj
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_span
  have hdeg : ∀ s : Finset ℕ,
      ((s.sort (· ≤ ·)).map fun j ↦ 4 * j + 1).sum = ∑ j ∈ s, (4 * j + 1) := fun s ↦ by
    calc ((s.sort (· ≤ ·)).map fun j ↦ 4 * j + 1).sum
        = (Multiset.map (fun j ↦ 4 * j + 1) ↑(s.sort (· ≤ ·))).sum :=
          (Multiset.sum_coe _).symm.trans (by rw [Multiset.map_coe])
      _ = (Multiset.map (fun j ↦ 4 * j + 1) s.val).sum := by rw [Finset.sort_eq]
      _ = ∑ j ∈ s, (4 * j + 1) := rfl
  have hproj_sub : ∀ s : { u : Finset ℕ // u ⊆ Finset.Ico 1 n },
      s.1 ≠ Finset.Ico 1 n →
      AltAlgebra.proj k (((s.1.sort (· ≤ ·)).map β).prod) = 0 := fun s hs_ne ↦ by
    have hssub : s.1 ⊂ Finset.Ico 1 n := ssubset_of_subset_of_ne s.2 hs_ne
    have hex := Finset.exists_of_ssubset hssub
    have hlt : ∑ j ∈ s.1, (4 * j + 1) < k := by
      calc ∑ j ∈ s.1, (4 * j + 1)
          < ∑ j ∈ Finset.Ico 1 n, (4 * j + 1) :=
            Finset.sum_lt_sum_of_subset s.2 hex.choose_spec.1 hex.choose_spec.2 (by omega)
              (fun j _ _ ↦ by omega)
        _ = k := sum_four_mul_add_one_Ico hn
    rw [list_prod_symTraceForm_homog, AltAlgebra.proj_of_ne (by rw [hdeg]; omega)]
  let topSub : { u : Finset ℕ // u ⊆ Finset.Ico 1 n } := ⟨Finset.Ico 1 n, fun _ hx ↦ hx⟩
  refine ⟨f topSub, ?_⟩
  have hproj_eq : ω = f topSub • AltAlgebra.proj k (((topSub.1.sort (· ≤ ·)).map β).prod) := by
    have h1 := congrArg (AltAlgebra.proj k) hf.symm
    rw [AltAlgebra.proj_of, Finsupp.sum, map_sum] at h1
    rw [h1]
    by_cases htop : topSub ∈ f.support
    · rw [Finset.sum_eq_single topSub]
      · exact map_smul _ _ _
      · intro s _ hs_ne
        rw [map_smul, hproj_sub s (fun h ↦ hs_ne (Subtype.ext h)), smul_zero]
      · intro hnot; exact absurd htop hnot
    · have hf0 : f topSub = 0 := Finsupp.notMem_support_iff.mp htop
      rw [hf0, zero_smul]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_ne : s ≠ topSub := fun h ↦ htop (h ▸ hs)
      rw [map_smul, hproj_sub s (fun h ↦ hs_ne (Subtype.ext h)), smul_zero]
  have htop_homog : (((Finset.Ico 1 n).sort (· ≤ ·)).map β).prod =
      AltAlgebra.of k (AltAlgebra.proj k ((((Finset.Ico 1 n).sort (· ≤ ·)).map β).prod)) := by
    have h := list_prod_symTraceForm_homog (2 * n) ((Finset.Ico 1 n).sort (· ≤ ·))
    rwa [hdeg, sum_four_mul_add_one_Ico hn] at h
  rw [hproj_eq, map_smul, ← htop_homog]

end SymTraceGeneration

/-! ### 4. Horizontality Sharpness Witness on `2 × 2` Symmetric Matrices -/

section SymTraceWitnesses

/-- **Horizontality sharpness witness (`m = 2`)**: `symTraceForm 2 1` is `O(2, ℝ)`-invariant, yet
its interior product with `symOne 2` is nonzero and `AltAlgebra.of 1 (symTraceForm 2 1)` does not
belong to the `I_2`-horizontal trace subalgebra (`1 ≤ j`). -/
theorem of_symTraceForm_fin_two_one_not_mem_horizontal_adjoin :
    (∀ g : Matrix.orthogonalGroup (Fin 2) ℝ,
      (symTraceForm 2 1).compContinuousLinearMap
        (Matrix.symmetricCongruenceLinearMap
          (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).toContinuousLinearMap = symTraceForm 2 1) ∧
    AltAlgebra.interiorProd (symOne 2) (AltAlgebra.of 1 (symTraceForm 2 1)) ≠ 0 ∧
    AltAlgebra.of 1 (symTraceForm 2 1) ∉ Algebra.adjoin ℝ
      { x : AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) |
        ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ 2 ∧ x = ((symIdForm 2) ^ (4 * j + 1)).trace } := by
  refine ⟨symTraceForm_comp_orthogonalGroup 2 1, fun h0 ↦ ?_, fun hmem ↦ ?_⟩
  · rw [interiorProd_symOne_of_symTraceForm_one] at h0
    have hproj := congrArg (fun x ↦ AltAlgebra.proj 0 x 0) h0
    simp at hproj
  · have h0 := ((of_mem_adjoin_symTraceForm_horizontal_iff (by omega) 1
      (symTraceForm 2 1)).mp hmem).2
    rw [interiorProd_symOne_of_symTraceForm_one] at h0
    have hproj := congrArg (fun x ↦ AltAlgebra.proj 0 x 0) h0
    simp at hproj

end SymTraceWitnesses

end Matrix
