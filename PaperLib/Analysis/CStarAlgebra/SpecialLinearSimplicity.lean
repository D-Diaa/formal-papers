module

public import PaperLib.Analysis.CStarAlgebra.PowersSimplicity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Powers' Property, $C^*$-Simplicity, and Unique Trace for $\mathrm{SL}(3, \mathbb{Z})$

This module proves that the discrete group $\mathrm{SL}(3, \mathbb{Z})$ satisfies Powers'
conjugate-averaging property (`Group.HasPowersProperty`) under standard Lean axioms, and deduces
that its reduced group $C^*$-algebra $C^*_r(\mathrm{SL}(3, \mathbb{Z}))$ is simple and admits a
unique tracial state, contrasted with the finite quotient $\mathrm{SL}(3, \mathbb{Z}/2\mathbb{Z})$.

## Main declarations

* `Matrix.SpecialLinearGroup.hasPowersProperty_fin_three_int`: $\mathrm{SL}(3, \mathbb{Z})$
  satisfies Powers' conjugate-averaging property.
* `Matrix.SpecialLinearGroup.isSimpleCStarAlgebra_reducedGroupCStar_fin_three_int`: the reduced
  group $C^*_r(\mathrm{SL}(3, \mathbb{Z}))$ is simple.
* `Matrix.SpecialLinearGroup.eq_canonicalGroupTrace_reducedGroupCStar_fin_three_int`,
  `Matrix.SpecialLinearGroup.eq_canonicalGroupTracePositive_reducedGroupCStar_fin_three_int`:
  uniqueness of continuous normalized tracial linear functionals and tracial states on
  $C^*_r(\mathrm{SL}(3, \mathbb{Z}))$.
* `Matrix.SpecialLinearGroup.not_hasPowersProperty_fin_three_zmod_two`: sharpness contrast showing
  that the finite nontrivial quotient $\mathrm{SL}(3, \mathbb{Z}/2\mathbb{Z})$ does not satisfy
  Powers' property.
-/

public section

open scoped ComplexOrder

namespace Matrix.SpecialLinearGroup

/-! ### 1. Multivariate Polynomial Non-Vanishing on Integer Points -/

private inductive PolyExpr (σ : Type) : Type
  | const (c : ℝ) : PolyExpr σ
  | var (i : σ) : PolyExpr σ
  | add (p q : PolyExpr σ) : PolyExpr σ
  | neg (p : PolyExpr σ) : PolyExpr σ
  | mul (p q : PolyExpr σ) : PolyExpr σ

private def PolyExpr.eval {σ : Type} : PolyExpr σ → (σ → ℝ) → ℝ
  | .const c, _ => c
  | .var i, t => t i
  | .add p q, t => p.eval t + q.eval t
  | .neg p, t => -p.eval t
  | .mul p q, t => p.eval t * q.eval t

private def PolyExpr.reindex {σ τ : Type} (f : σ → τ) : PolyExpr σ → PolyExpr τ
  | .const c => .const c
  | .var i => .var (f i)
  | .add p q => .add (p.reindex f) (q.reindex f)
  | .neg p => .neg (p.reindex f)
  | .mul p q => .mul (p.reindex f) (q.reindex f)

private lemma PolyExpr.eval_reindex {σ τ : Type} (f : σ → τ) (p : PolyExpr σ) (t : τ → ℝ) :
    (p.reindex f).eval t = p.eval (t ∘ f) := by
  induction p with
  | const _ | var _ => rfl
  | add _ _ ihp ihq => simp [PolyExpr.reindex, PolyExpr.eval, ihp, ihq]
  | neg _ ih => simp [PolyExpr.reindex, PolyExpr.eval, ih]
  | mul _ _ ihp ihq => simp [PolyExpr.reindex, PolyExpr.eval, ihp, ihq]

private def PolyExpr.sumRange {σ : Type} : ℕ → (ℕ → PolyExpr σ) → PolyExpr σ
  | 0, _ => .const 0
  | n + 1, f => .add (PolyExpr.sumRange n f) (f n)

private lemma PolyExpr.eval_sumRange {σ : Type} (n : ℕ) (f : ℕ → PolyExpr σ) (t : σ → ℝ) :
    (PolyExpr.sumRange n f).eval t = ∑ j ∈ Finset.range n, (f j).eval t := by
  induction n with
  | zero => simp [PolyExpr.sumRange, PolyExpr.eval]
  | succ n ih => rw [Finset.sum_range_succ]; simp [PolyExpr.sumRange, PolyExpr.eval, ih]

private noncomputable def PolyExpr.toUnivariate {m : ℕ} :
    PolyExpr (Fin (m + 1)) → (Fin m → ℝ) → Polynomial ℝ
  | .const c, _ => Polynomial.C c
  | .var i, t' => Fin.cases Polynomial.X (fun j ↦ Polynomial.C (t' j)) i
  | .add p q, t' => p.toUnivariate t' + q.toUnivariate t'
  | .neg p, t' => -p.toUnivariate t'
  | .mul p q, t' => p.toUnivariate t' * q.toUnivariate t'

private lemma PolyExpr.eval_toUnivariate {m : ℕ} (p : PolyExpr (Fin (m + 1))) (x : ℝ)
    (t' : Fin m → ℝ) : (p.toUnivariate t').eval x = p.eval (Fin.cons x t') := by
  induction p with
  | const _ => simp [PolyExpr.toUnivariate, PolyExpr.eval]
  | var i => refine Fin.cases ?_ ?_ i <;> simp [PolyExpr.toUnivariate, PolyExpr.eval]
  | add _ _ ihp ihq => simp [PolyExpr.toUnivariate, PolyExpr.eval, ihp, ihq]
  | neg _ ih => simp [PolyExpr.toUnivariate, PolyExpr.eval, ih]
  | mul _ _ ihp ihq => simp [PolyExpr.toUnivariate, PolyExpr.eval, ihp, ihq]

private def PolyExpr.coeffExpr {m : ℕ} : PolyExpr (Fin (m + 1)) → ℕ → PolyExpr (Fin m)
  | .const c, k => if k = 0 then .const c else .const 0
  | .var i, k => Fin.cases (if k = 1 then .const 1 else .const 0)
      (fun j ↦ if k = 0 then .var j else .const 0) i
  | .add p q, k => .add (p.coeffExpr k) (q.coeffExpr k)
  | .neg p, k => .neg (p.coeffExpr k)
  | .mul p q, k => PolyExpr.sumRange (k + 1) fun j ↦ .mul (p.coeffExpr j) (q.coeffExpr (k - j))

private lemma PolyExpr.eval_coeffExpr {m : ℕ} (p : PolyExpr (Fin (m + 1))) (k : ℕ)
    (t' : Fin m → ℝ) : (p.coeffExpr k).eval t' = (p.toUnivariate t').coeff k := by
  induction p generalizing k with
  | const c =>
    by_cases hk : k = 0 <;>
      simp [PolyExpr.coeffExpr, PolyExpr.toUnivariate, PolyExpr.eval, Polynomial.coeff_C, hk]
  | var i =>
    refine Fin.cases ?_ ?_ i
    · by_cases hk : k = 1
      · subst hk
        simp [PolyExpr.coeffExpr, PolyExpr.toUnivariate, PolyExpr.eval, Polynomial.coeff_X]
      · simp [PolyExpr.coeffExpr, PolyExpr.toUnivariate, PolyExpr.eval, Polynomial.coeff_X, hk,
          Ne.symm hk]
    · intro j; by_cases hk : k = 0 <;>
        simp [PolyExpr.coeffExpr, PolyExpr.toUnivariate, PolyExpr.eval, Polynomial.coeff_C, hk]
  | add _ _ ihp ihq => simp [PolyExpr.coeffExpr, PolyExpr.toUnivariate, PolyExpr.eval, ihp, ihq]
  | neg _ ih => simp [PolyExpr.coeffExpr, PolyExpr.toUnivariate, PolyExpr.eval, ih]
  | mul p q ihp ihq =>
    simp only [PolyExpr.coeffExpr, PolyExpr.toUnivariate, PolyExpr.eval_sumRange]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (p.toUnivariate t').coeff i * (q.toUnivariate t').coeff j) k]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [PolyExpr.eval, ihp, ihq]

private lemma exists_nat_eval_ne_zero_of_polynomial_ne_zero {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    ∃ n : ℕ, Q.eval (n : ℝ) ≠ 0 := by
  classical
  by_contra hall; push Not at hall
  let I : Finset ℝ := (Finset.range (Q.roots.card + 1)).image (Nat.cast : ℕ → ℝ)
  have hsub : I ⊆ Q.roots.toFinset := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
    exact (Multiset.mem_toFinset).mpr ((Polynomial.mem_roots hQ).mpr (hall n))
  have hcard_I : I.card = Q.roots.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hle1 : I.card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
  omega

private lemma PolyExpr.exists_int_forall_ne_zero_fin :
    ∀ (m : ℕ) {α : Type*} (S : Finset α) (P : α → PolyExpr (Fin m)),
      (∀ a ∈ S, ∃ t : Fin m → ℝ, (P a).eval t ≠ 0) →
      ∃ z : Fin m → ℤ, ∀ a ∈ S, (P a).eval (fun i ↦ (z i : ℝ)) ≠ 0
  | 0, _, S, P, hP => ⟨Fin.elim0, fun a ha ↦ by
      obtain ⟨t, ht⟩ := hP a ha
      have hsub : (fun i : Fin 0 ↦ ((Fin.elim0 i : ℤ) : ℝ)) = t := Subsingleton.elim _ _
      rwa [hsub]⟩
  | m + 1, _, S, P, hP => by
    classical
    have hex_k : ∀ a : {x // x ∈ S},
        ∃ (k : ℕ) (t' : Fin m → ℝ), ((P a.1).coeffExpr k).eval t' ≠ 0 := fun ⟨a, ha⟩ ↦ by
      obtain ⟨t, ht⟩ := hP a ha
      rw [← Fin.cons_self_tail t, ← PolyExpr.eval_toUnivariate] at ht
      have hpoly_ne : (P a).toUnivariate (Fin.tail t) ≠ 0 := fun h0 ↦ by simp [h0] at ht
      have hcoeff : ∃ k : ℕ, ((P a).toUnivariate (Fin.tail t)).coeff k ≠ 0 := by
        by_contra hall; push Not at hall
        exact hpoly_ne (by ext k; simp [hall k])
      obtain ⟨k, hk⟩ := hcoeff
      exact ⟨k, Fin.tail t, by rwa [PolyExpr.eval_coeffExpr]⟩
    choose kfn tfn hkt using hex_k
    obtain ⟨z', hz'⟩ := PolyExpr.exists_int_forall_ne_zero_fin m Finset.univ
      (fun a ↦ (P a.1).coeffExpr (kfn a)) (fun a _ ↦ ⟨tfn a, hkt a⟩)
    let r' : Fin m → ℝ := fun i ↦ (z' i : ℝ)
    have hQ_ne : ∀ a ∈ S, (P a).toUnivariate r' ≠ 0 := fun a ha hzero ↦ by
      have hcoeff0 := hz' ⟨a, ha⟩ (Finset.mem_univ _)
      rw [PolyExpr.eval_coeffExpr, hzero, Polynomial.coeff_zero] at hcoeff0
      exact hcoeff0 rfl
    obtain ⟨n, hn⟩ := exists_nat_eval_ne_zero_of_polynomial_ne_zero
      (Finset.prod_ne_zero_iff.mpr hQ_ne)
    let z : Fin (m + 1) → ℤ := Fin.cons (n : ℤ) z'
    refine ⟨z, fun a ha ↦ ?_⟩
    have hcons : (fun i : Fin (m + 1) ↦ (z i : ℝ)) = Fin.cons (n : ℝ) r' := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [z, r']
    rw [hcons, ← PolyExpr.eval_toUnivariate]
    rw [Polynomial.eval_prod] at hn
    exact Finset.prod_ne_zero_iff.mp hn a ha

private lemma PolyExpr.exists_int_forall_ne_zero {σ : Type} [Finite σ] {α : Type*}
    (S : Finset α) (P : α → PolyExpr σ)
    (hP : ∀ a ∈ S, ∃ t : σ → ℝ, (P a).eval t ≠ 0) :
    ∃ z : σ → ℤ, ∀ a ∈ S, (P a).eval (fun i ↦ (z i : ℝ)) ≠ 0 := by
  cases nonempty_fintype σ
  let e := Fintype.equivFin σ
  obtain ⟨z', hz'⟩ := PolyExpr.exists_int_forall_ne_zero_fin (Fintype.card σ) S
    (fun a ↦ (P a).reindex e) (fun a ha ↦ by
      obtain ⟨t, ht⟩ := hP a ha
      refine ⟨t ∘ e.symm, ?_⟩
      rw [PolyExpr.eval_reindex, show (t ∘ e.symm) ∘ e = t by ext x; simp]
      exact ht)
  refine ⟨z' ∘ e, fun a ha ↦ ?_⟩
  have h := hz' a ha; rwa [PolyExpr.eval_reindex] at h

/-! ### 2. Zariski Density of $\mathrm{SL}(3, \mathbb{Z})$ in $\mathrm{SL}(3, \mathbb{R})$ -/

private abbrev TransvecSlot : Type := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

private def evalProg {R : Type*} [CommRing R] {σ : Type} (L : List (TransvecSlot × σ))
    (c : σ → R) : SpecialLinearGroup (Fin 3) R :=
  (L.map fun e ↦ transvection e.1.2 (c e.2)).prod

private lemma evalProg_append {R : Type*} [CommRing R] {σ : Type}
    (L₁ L₂ : List (TransvecSlot × σ)) (c : σ → R) :
    evalProg (L₁ ++ L₂) c = evalProg L₁ c * evalProg L₂ c := by
  simp [evalProg, List.map_append, List.prod_append]

private lemma evalProg_map_var {R : Type*} [CommRing R] {σ τ : Type} (f : σ → τ)
    (L : List (TransvecSlot × σ)) (c : τ → R) :
    evalProg (L.map (Prod.map id f)) c = evalProg L (c ∘ f) := by
  simp [evalProg, List.map_map, Function.comp_def]

private lemma evalProg_zero {R : Type*} [CommRing R] {σ : Type} (L : List (TransvecSlot × σ)) :
    evalProg L (0 : σ → R) = 1 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [evalProg, List.map_cons, List.prod_cons]
    change transvection e.1.2 0 * evalProg L 0 = 1
    rw [transvection_coeff_zero, ih, one_mul]

private lemma evalProg_reverse_neg {R : Type*} [CommRing R] {σ : Type}
    (L : List (TransvecSlot × σ)) (c : σ → R) :
    evalProg L.reverse (-c) = (evalProg L c)⁻¹ := by
  induction L with
  | nil => simp [evalProg]
  | cons e L ih => rw [List.reverse_cons, evalProg_append, ih]; simp [evalProg, transvection_inv]

private lemma map_evalProg {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {σ : Type}
    (L : List (TransvecSlot × σ)) (c : σ → R) :
    map f (evalProg L c) = evalProg L (f ∘ c) := by
  induction L with
  | nil => simp [evalProg]
  | cons e L ih =>
    rw [evalProg, List.map_cons, List.prod_cons, map_mul, map_transvection]
    change transvection e.1.2 (f (c e.2)) * map f (evalProg L c) = _
    rw [ih]; rfl

private lemma exists_prog_of_sl3_real (g : SpecialLinearGroup (Fin 3) ℝ) :
    ∃ (σ : Type) (_ : Finite σ) (L : List (TransvecSlot × σ)) (c : σ → ℝ),
      evalProg L c = g := by
  have hg : g ∈ Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct (Fin 3) ℝ → SpecialLinearGroup (Fin 3) ℝ)) := by
    rw [closure_range_toSpecialLinearGroup_eq_top_of_field]; exact Subgroup.mem_top g
  refine Subgroup.closure_induction
    (fun x hx ↦ ?_) ⟨PEmpty, inferInstance, [], PEmpty.elim, rfl⟩
    (fun x y _ _ hx hy ↦ ?_) (fun x _ hx ↦ ?_) hg
  · rcases hx with ⟨t, rfl⟩
    refine ⟨PUnit, inferInstance, [(⟨(t.i, t.j), t.hij⟩, PUnit.unit)], fun _ ↦ t.c, ?_⟩
    simp [evalProg, TransvectionStruct.toSpecialLinearGroup_def]
  · obtain ⟨σ₁, _, L₁, c₁, rfl⟩ := hx; obtain ⟨σ₂, _, L₂, c₂, rfl⟩ := hy
    refine ⟨σ₁ ⊕ σ₂, inferInstance,
      L₁.map (Prod.map id Sum.inl) ++ L₂.map (Prod.map id Sum.inr), Sum.elim c₁ c₂, ?_⟩
    rw [evalProg_append, evalProg_map_var, evalProg_map_var]; rfl
  · obtain ⟨σ, _, L, c, rfl⟩ := hx
    exact ⟨σ, inferInstance, L.reverse, -c, evalProg_reverse_neg L c⟩

private lemma exists_common_prog_of_finset {α : Type*} (S : Finset α)
    (gfn : α → SpecialLinearGroup (Fin 3) ℝ) :
    ∃ (σ : Type) (_ : Finite σ) (L : List (TransvecSlot × σ)),
      ∀ a ∈ S, ∃ c : σ → ℝ, evalProg L c = gfn a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨PEmpty, inferInstance, [], fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | insert a₀ T _ ih =>
    obtain ⟨σ₁, _, L₁, hT⟩ := ih
    obtain ⟨σ₂, _, L₂, c₂, hc₂⟩ := exists_prog_of_sl3_real (gfn a₀)
    refine ⟨σ₁ ⊕ σ₂, inferInstance,
      L₁.map (Prod.map id Sum.inl) ++ L₂.map (Prod.map id Sum.inr), fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haT
    · refine ⟨Sum.elim 0 c₂, ?_⟩
      rw [evalProg_append, evalProg_map_var, evalProg_map_var]
      change evalProg L₁ 0 * evalProg L₂ c₂ = gfn a
      rw [evalProg_zero, one_mul, hc₂]
    · obtain ⟨c₁, hc₁⟩ := hT a haT
      refine ⟨Sum.elim c₁ 0, ?_⟩
      rw [evalProg_append, evalProg_map_var, evalProg_map_var]
      change evalProg L₁ c₁ * evalProg L₂ 0 = gfn a
      rw [evalProg_zero, mul_one, hc₁]

private def transvecEntryPoly {σ : Type} (e : TransvecSlot × σ) (i j : Fin 3) : PolyExpr σ :=
  .add (if i = j then .const 1 else .const 0)
    (if e.1.1.1 = i ∧ e.1.1.2 = j then .var e.2 else .const 0)

private lemma eval_transvecEntryPoly {σ : Type} (e : TransvecSlot × σ) (i j : Fin 3)
    (t : σ → ℝ) :
    (transvecEntryPoly e i j).eval t =
      ((transvection e.1.2 (t e.2) : SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [transvection_coe]
  simp only [transvecEntryPoly, PolyExpr.eval, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  congr 1 <;> split_ifs <;> rfl

private def progEntryPoly {σ : Type} : List (TransvecSlot × σ) → Fin 3 → Fin 3 → PolyExpr σ
  | [], i, j => if i = j then .const 1 else .const 0
  | e :: L, i, j =>
      .add (.add (.mul (transvecEntryPoly e i 0) (progEntryPoly L 0 j))
                 (.mul (transvecEntryPoly e i 1) (progEntryPoly L 1 j)))
           (.mul (transvecEntryPoly e i 2) (progEntryPoly L 2 j))

private lemma eval_progEntryPoly {σ : Type} (L : List (TransvecSlot × σ)) (i j : Fin 3)
    (t : σ → ℝ) :
    (progEntryPoly L i j).eval t =
      ((evalProg L t : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  induction L generalizing i j with
  | nil => by_cases hij : i = j <;> simp [progEntryPoly, evalProg, PolyExpr.eval, hij]
  | cons e L ih =>
    simp [progEntryPoly, PolyExpr.eval, eval_transvecEntryPoly, ih, evalProg, Matrix.mul_apply,
      Fin.sum_univ_three]

private inductive IsMatrixPoly : (Matrix (Fin 3) (Fin 3) ℝ → ℝ) → Prop
  | const (c : ℝ) : IsMatrixPoly (fun _ ↦ c)
  | entry (i j : Fin 3) : IsMatrixPoly (fun M ↦ M i j)
  | add {f g} : IsMatrixPoly f → IsMatrixPoly g → IsMatrixPoly (fun M ↦ f M + g M)
  | neg {f} : IsMatrixPoly f → IsMatrixPoly (fun M ↦ -f M)
  | mul {f g} : IsMatrixPoly f → IsMatrixPoly g → IsMatrixPoly (fun M ↦ f M * g M)

private lemma IsMatrixPoly.sub {f g : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hf : IsMatrixPoly f) (hg : IsMatrixPoly g) : IsMatrixPoly (fun M ↦ f M - g M) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private lemma IsMatrixPoly.exists_polyExpr {σ : Type} (L : List (TransvecSlot × σ))
    {f : Matrix (Fin 3) (Fin 3) ℝ → ℝ} (hf : IsMatrixPoly f) :
    ∃ p : PolyExpr σ, ∀ t : σ → ℝ,
      p.eval t = f ((evalProg L t : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  induction hf with
  | const c => exact ⟨.const c, fun _ ↦ rfl⟩
  | entry i j => exact ⟨progEntryPoly L i j, eval_progEntryPoly L i j⟩
  | add _ _ ihf ihg =>
    obtain ⟨pf, hpf⟩ := ihf; obtain ⟨pg, hpg⟩ := ihg
    exact ⟨.add pf pg, fun t ↦ by simp [PolyExpr.eval, hpf t, hpg t]⟩
  | neg _ ihf => obtain ⟨pf, hpf⟩ := ihf; exact ⟨.neg pf, fun t ↦ by simp [PolyExpr.eval, hpf t]⟩
  | mul _ _ ihf ihg =>
    obtain ⟨pf, hpf⟩ := ihf; obtain ⟨pg, hpg⟩ := ihg
    exact ⟨.mul pf pg, fun t ↦ by simp [PolyExpr.eval, hpf t, hpg t]⟩

private lemma exists_sl3_int_forall_isMatrixPoly_ne_zero {α : Type*} (S : Finset α)
    (P : α → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (hpoly : ∀ a ∈ S, IsMatrixPoly (P a))
    (hP : ∀ a ∈ S, ∃ g : SpecialLinearGroup (Fin 3) ℝ, P a (g : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0) :
    ∃ γ : SpecialLinearGroup (Fin 3) ℤ,
      ∀ a ∈ S, P a ((map (Int.castRingHom ℝ) γ : SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := by
  classical
  have hgfn : ∀ a : α, ∃ g : SpecialLinearGroup (Fin 3) ℝ,
      a ∈ S → P a (g : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := fun a ↦
    if ha : a ∈ S then let ⟨g, hg⟩ := hP a ha; ⟨g, fun _ ↦ hg⟩
    else ⟨1, fun h ↦ False.elim (ha h)⟩
  choose gfn hgfn using hgfn
  obtain ⟨σ, _, L, hL⟩ := exists_common_prog_of_finset S gfn
  have hex_p : ∀ a : α, ∃ p : PolyExpr σ, a ∈ S → ∀ t : σ → ℝ,
      p.eval t = P a ((evalProg L t : SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) := fun a ↦
    if ha : a ∈ S then let ⟨p, hp⟩ := (hpoly a ha).exists_polyExpr L; ⟨p, fun _ ↦ hp⟩
    else ⟨.const 0, fun h ↦ False.elim (ha h)⟩
  choose pfn hpfn using hex_p
  obtain ⟨z, hz⟩ := PolyExpr.exists_int_forall_ne_zero S pfn (fun a ha ↦ by
    obtain ⟨c, hc⟩ := hL a ha; exact ⟨c, by rw [hpfn a ha c, hc]; exact hgfn a ha⟩)
  refine ⟨evalProg L z, fun a ha ↦ ?_⟩
  have hza := hz a ha; rw [hpfn a ha] at hza
  have hcast : evalProg L (fun i ↦ (z i : ℝ)) = map (Int.castRingHom ℝ) (evalProg L z) := by
    rw [map_evalProg]; rfl
  rwa [hcast] at hza

/-! ### 3. Non-Scalar Faithfulness and General-Position Configurations -/

private def toRealMat (g : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((map (Int.castRingHom ℝ) g : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)

private lemma toRealMat_one : toRealMat 1 = 1 := by simp [toRealMat]

private lemma toRealMat_mul (g h : SpecialLinearGroup (Fin 3) ℤ) :
    toRealMat (g * h) = toRealMat g * toRealMat h := by simp [toRealMat, map_mul, coe_mul]

private lemma toRealMat_pow (g : SpecialLinearGroup (Fin 3) ℤ) (n : ℕ) :
    toRealMat (g ^ n) = toRealMat g ^ n := by simp [toRealMat, map_pow, coe_pow]

private lemma toRealMat_det (g : SpecialLinearGroup (Fin 3) ℤ) :
    Matrix.det (toRealMat g) = 1 := det_coe _

private lemma toRealMat_inv_mul (g : SpecialLinearGroup (Fin 3) ℤ) :
    toRealMat g⁻¹ * toRealMat g = 1 := by rw [← toRealMat_mul, inv_mul_cancel, toRealMat_one]

private lemma toRealMat_injective : Function.Injective toRealMat := fun _ _ hgh ↦
  map_intCast_inj.mp (Subtype.ext hgh)

private def cofactorMatrix {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![M 1 1 * M 2 2 - M 1 2 * M 2 1, -(M 0 1 * M 2 2 - M 0 2 * M 2 1),
       M 0 1 * M 1 2 - M 0 2 * M 1 1;
     -(M 1 0 * M 2 2 - M 1 2 * M 2 0), M 0 0 * M 2 2 - M 0 2 * M 2 0,
       -(M 0 0 * M 1 2 - M 0 2 * M 1 0);
     M 1 0 * M 2 1 - M 1 1 * M 2 0, -(M 0 0 * M 2 1 - M 0 1 * M 2 0),
       M 0 0 * M 1 1 - M 0 1 * M 1 0]

private lemma mul_cofactorMatrix {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M * cofactorMatrix M = Matrix.det M • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cofactorMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

private lemma cofactorMatrix_mul {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    cofactorMatrix M * M = Matrix.det M • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cofactorMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

private lemma coe_inv_eq_cofactorMatrix (g : SpecialLinearGroup (Fin 3) ℝ) :
    ((g⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      cofactorMatrix (g : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h1 : (g : Matrix (Fin 3) (Fin 3) ℝ) * cofactorMatrix (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    rw [mul_cofactorMatrix, det_coe, one_smul]
  calc ((g⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
      = ↑(g⁻¹) * ((g : Matrix (Fin 3) (Fin 3) ℝ) * cofactorMatrix ↑g) := by rw [h1, Matrix.mul_one]
    _ = (↑(g⁻¹) * (g : Matrix (Fin 3) (Fin 3) ℝ)) * cofactorMatrix ↑g :=
        (Matrix.mul_assoc _ _ _).symm
    _ = cofactorMatrix (g : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [← coe_mul, inv_mul_cancel, coe_one, Matrix.one_mul]

private lemma toRealMat_inv_eq_cofactorMatrix (g : SpecialLinearGroup (Fin 3) ℤ) :
    toRealMat g⁻¹ = cofactorMatrix (toRealMat g) := by
  unfold toRealMat; rw [map_inv, coe_inv_eq_cofactorMatrix]

private lemma isMatrixPoly_cofactor (i j : Fin 3) :
    IsMatrixPoly (fun M ↦ cofactorMatrix M i j) := by
  fin_cases i <;> fin_cases j <;> simp only [cofactorMatrix, Matrix.of_apply]
  all_goals
    first
    | exact ((IsMatrixPoly.entry _ _).mul (IsMatrixPoly.entry _ _)).sub
        ((IsMatrixPoly.entry _ _).mul (IsMatrixPoly.entry _ _))
    | exact (((IsMatrixPoly.entry _ _).mul (IsMatrixPoly.entry _ _)).sub
        ((IsMatrixPoly.entry _ _).mul (IsMatrixPoly.entry _ _))).neg

private lemma isMatrixPoly_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {u : Matrix (Fin 3) (Fin 3) ℝ → Fin 3 → ℝ}
    (hA : ∀ i j, IsMatrixPoly (fun M ↦ A M i j)) (hu : ∀ j, IsMatrixPoly (fun M ↦ u M j))
    (i : Fin 3) : IsMatrixPoly (fun M ↦ (A M *ᵥ u M) i) := by
  have h : (fun M ↦ (A M *ᵥ u M) i) =
      fun M ↦ (A M i 0 * u M 0 + A M i 1 * u M 1) + A M i 2 * u M 2 := by
    ext M; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
  rw [h]; exact (((hA i 0).mul (hu 0)).add ((hA i 1).mul (hu 1))).add ((hA i 2).mul (hu 2))

private lemma isMatrixPoly_dot {u w : Matrix (Fin 3) (Fin 3) ℝ → Fin 3 → ℝ}
    (hu : ∀ i, IsMatrixPoly (fun M ↦ u M i)) (hw : ∀ i, IsMatrixPoly (fun M ↦ w M i)) :
    IsMatrixPoly (fun M ↦ u M ⬝ᵥ w M) := by
  have h : (fun M ↦ u M ⬝ᵥ w M) =
      fun M ↦ (u M 0 * w M 0 + u M 1 * w M 1) + u M 2 * w M 2 := by
    ext M; simp [dotProduct, Fin.sum_univ_three, add_assoc]
  rw [h]; exact (((hu 0).mul (hw 0)).add ((hu 1).mul (hw 1))).add ((hu 2).mul (hw 2))

private lemma isMatrixPoly_cross {u w : Matrix (Fin 3) (Fin 3) ℝ → Fin 3 → ℝ}
    (hu : ∀ i, IsMatrixPoly (fun M ↦ u M i)) (hw : ∀ i, IsMatrixPoly (fun M ↦ w M i))
    (i : Fin 3) : IsMatrixPoly (fun M ↦ crossProduct (u M) (w M) i) := by
  fin_cases i
  · change IsMatrixPoly fun M ↦ crossProduct (u M) (w M) 0
    rw [show (fun M ↦ crossProduct (u M) (w M) 0) = fun M ↦ u M 1 * w M 2 - u M 2 * w M 1 by
      ext M; simp [cross_apply]]
    exact ((hu 1).mul (hw 2)).sub ((hu 2).mul (hw 1))
  · change IsMatrixPoly fun M ↦ crossProduct (u M) (w M) 1
    rw [show (fun M ↦ crossProduct (u M) (w M) 1) = fun M ↦ u M 2 * w M 0 - u M 0 * w M 2 by
      ext M; simp [cross_apply]]
    exact ((hu 2).mul (hw 0)).sub ((hu 0).mul (hw 2))
  · change IsMatrixPoly fun M ↦ crossProduct (u M) (w M) 2
    rw [show (fun M ↦ crossProduct (u M) (w M) 2) = fun M ↦ u M 0 * w M 1 - u M 1 * w M 0 by
      ext M; simp [cross_apply]]
    exact ((hu 0).mul (hw 1)).sub ((hu 1).mul (hw 0))

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private noncomputable def psi : ℝ := (1 - Real.sqrt 5) / 2

private noncomputable def lam1 : ℝ := (3 + Real.sqrt 5) / 2

private noncomputable def lam3 : ℝ := (3 - Real.sqrt 5) / 2

private noncomputable def n1 : ℝ := (5 + Real.sqrt 5) / 2

private noncomputable def n3 : ℝ := (5 - Real.sqrt 5) / 2

private noncomputable def v1 : Fin 3 → ℝ := ![phi, 1, 0]

private def v2 : Fin 3 → ℝ := ![0, 0, 1]

private noncomputable def v3 : Fin 3 → ℝ := ![psi, 1, 0]

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma two_lt_sqrt5 : (2 : ℝ) < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt5_pos : 0 < Real.sqrt 5 := by linarith [two_lt_sqrt5]

private lemma v1_ne_zero : v1 ≠ 0 := fun h ↦ by have := congr_fun h 1; norm_num [v1] at this

private lemma v3_ne_zero : v3 ≠ 0 := fun h ↦ by have := congr_fun h 1; norm_num [v3] at this

private lemma n1_pos : 0 < n1 := by dsimp [n1]; linarith [two_lt_sqrt5]

private lemma n3_pos : 0 < n3 := by dsimp [n3]; linarith [sqrt5_lt_three]

private lemma v1_dot_v1 : v1 ⬝ᵥ v1 = n1 := by
  simp [v1, n1, phi, dotProduct, Fin.sum_univ_three]; nlinarith [sqrt5_sq]

private lemma dot_self_pos_of_ne_zero {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  have hex : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra h; push Not at h; exact hu (by ext i; fin_cases i <;> simp [h])
  simp only [dotProduct, Fin.sum_univ_three]
  rcases hex with h0 | h1 | h2
  · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
  · nlinarith [mul_self_nonneg (u 0), mul_self_pos.mpr h1, mul_self_nonneg (u 2)]
  · nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_pos.mpr h2]

private lemma exists_sl3_real_col_zero {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    ∃ M : SpecialLinearGroup (Fin 3) ℝ, (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0] = a := by
  by_cases h0 : a 0 ≠ 0
  · refine ⟨⟨!![a 0, 0, 0; a 1, (a 0)⁻¹, 0; a 2, 0, 1], by simp [Matrix.det_fin_three, h0]⟩, ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · push Not at h0; by_cases h1 : a 1 ≠ 0
    · refine ⟨⟨!![a 0, -(a 1)⁻¹, 0; a 1, 0, 0; a 2, 0, 1],
          by simp [Matrix.det_fin_three, h0, h1]⟩, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · push Not at h1
      have h2 : a 2 ≠ 0 := fun h2 ↦ ha (by ext i; fin_cases i <;> simp [h0, h1, h2])
      refine ⟨⟨!![a 0, 0, -(a 2)⁻¹; a 1, 1, 0; a 2, 0, 0],
          by simp [Matrix.det_fin_three, h0, h1, h2]⟩, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma exists_sl3_real_mulVec_eq {a b : Fin 3 → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ M : SpecialLinearGroup (Fin 3) ℝ, (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ a = b := by
  obtain ⟨M₁, hM₁⟩ := exists_sl3_real_col_zero ha; obtain ⟨M₂, hM₂⟩ := exists_sl3_real_col_zero hb
  have hM₁' : ((M₁⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ a =
      ![1, 0, 0] := by
    rw [← hM₁, Matrix.mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, Matrix.one_mulVec]
  exact ⟨M₂ * M₁⁻¹, by rw [coe_mul, ← Matrix.mulVec_mulVec, hM₁', hM₂]⟩

private lemma exists_sl3_real_invTranspose_mulVec_eq {a b : Fin 3 → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ M : SpecialLinearGroup (Fin 3) ℝ,
      (cofactorMatrix (M : Matrix (Fin 3) (Fin 3) ℝ))ᵀ *ᵥ a = b := by
  obtain ⟨N, hN⟩ := exists_sl3_real_mulVec_eq ha hb
  exact ⟨N.transpose⁻¹, by
    rw [← coe_inv_eq_cofactorMatrix, inv_inv, coe_transpose, Matrix.transpose_transpose, hN]⟩

private lemma exists_vec_crossProduct_ne_zero {u : Fin 3 → ℝ} (hu : u ≠ 0) :
    ∃ b : Fin 3 → ℝ, b ≠ 0 ∧ crossProduct u b ≠ 0 := by
  by_cases h1 : crossProduct u ![1, 0, 0] ≠ 0
  · exact ⟨![1, 0, 0], fun h ↦ by have := congr_fun h 0; norm_num at this, h1⟩
  · push Not at h1
    refine ⟨![0, 1, 0], fun h ↦ by have := congr_fun h 1; norm_num at this, fun h2 ↦ hu ?_⟩
    have hu2 : u 2 = 0 := by have := congr_fun h1 1; simp [cross_apply] at this; linarith
    have hu1 : u 1 = 0 := by have := congr_fun h1 2; simp [cross_apply] at this; linarith
    have hu0 : u 0 = 0 := by have := congr_fun h2 2; simp [cross_apply] at this; linarith
    ext i; fin_cases i <;> simp [hu0, hu1, hu2]

private lemma exists_crossProduct_mulVec_ne_zero {g : SpecialLinearGroup (Fin 3) ℤ}
    (hg : g ≠ 1) : ∃ y : Fin 3 → ℝ, crossProduct y (toRealMat g *ᵥ y) ≠ 0 := by
  let A := toRealMat g
  have hA1 : A ≠ 1 := fun h ↦ hg (toRealMat_injective (by rwa [toRealMat_one]))
  by_contra hall; push Not at hall
  have hc (y : Fin 3 → ℝ) (i : Fin 3) :
      y (i + 1) * (A *ᵥ y) (i + 2) - y (i + 2) * (A *ᵥ y) (i + 1) = 0 := by
    have hi := congr_fun (hall y) i; fin_cases i <;> simpa [cross_apply] using hi
  have h20 : A 2 0 = 0 := by
    have := hc ![1, 0, 0] 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; linarith
  have h10 : A 1 0 = 0 := by
    have := hc ![1, 0, 0] 2; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; linarith
  have h21 : A 2 1 = 0 := by
    have := hc ![0, 1, 0] 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; linarith
  have h01 : A 0 1 = 0 := by
    have := hc ![0, 1, 0] 2; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; linarith
  have h12 : A 1 2 = 0 := by
    have := hc ![0, 0, 1] 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; linarith
  have h02 : A 0 2 = 0 := by
    have := hc ![0, 0, 1] 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; linarith
  have h11 : A 1 1 = A 0 0 := by
    have := hc ![1, 1, 0] 2; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; linarith
  have h22 : A 2 2 = A 0 0 := by
    have := hc ![1, 0, 1] 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; linarith
  have hdet : A 0 0 ^ 3 = 1 := by
    have hd : Matrix.det A = 1 := toRealMat_det g; rw [Matrix.det_fin_three] at hd
    simp only [h01, h02, h10, h12, h20, h21, h11, h22] at hd; linarith
  have h00 : A 0 0 = 1 := by
    rcases mul_eq_zero.mp
        (show (A 0 0 - 1) * ((A 0 0 + 1 / 2) ^ 2 + 3 / 4) = 0 by linarith) with hsub | hpos
    · linarith
    · nlinarith [sq_nonneg (A 0 0 + 1 / 2)]
  exact hA1 (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [h00, h11, h22, h01, h02, h10, h12, h20, h21])

private lemma exists_conj_witness_real {g : SpecialLinearGroup (Fin 3) ℤ} (hg : g ≠ 1) :
    ∃ M : SpecialLinearGroup (Fin 3) ℝ,
      v1 ⬝ᵥ (cofactorMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (toRealMat g *ᵥ ((M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v3))) ≠ 0 := by
  let A := toRealMat g; obtain ⟨y, hy⟩ := exists_crossProduct_mulVec_ne_zero hg
  let z := crossProduct y (A *ᵥ y); have hz_pos : 0 < z ⬝ᵥ z := dot_self_pos_of_ne_zero hy
  have hsqrt5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
  let s : ℝ := (z ⬝ᵥ z) * (Real.sqrt 5)⁻¹
  have hs_pos : 0 < s := mul_pos hz_pos (inv_pos.mpr sqrt5_pos)
  let ay := A *ᵥ y
  let Cmat : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s⁻¹ * ay 0, z 0, y 0; s⁻¹ * ay 1, z 1, y 1; s⁻¹ * ay 2, z 2, y 2]
  let Einv : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(Real.sqrt 5)⁻¹, -psi * (Real.sqrt 5)⁻¹, 0; 0, 0, -1;
       -(Real.sqrt 5)⁻¹, phi * (Real.sqrt 5)⁻¹, 0]
  have hdetC : Matrix.det Cmat = s⁻¹ * (z ⬝ᵥ z) := by
    simp [Cmat, z, Matrix.det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have hdetE : Matrix.det Einv = (Real.sqrt 5)⁻¹ := by
    simp [Einv, phi, psi, Matrix.det_fin_three]; field_simp [hsqrt5_ne]; nlinarith [sqrt5_sq]
  have hdetM : Matrix.det (Cmat * Einv) = 1 := by
    rw [Matrix.det_mul, hdetC, hdetE]; dsimp [s]; field_simp [hsqrt5_ne, ne_of_gt hz_pos]
  let M : SpecialLinearGroup (Fin 3) ℝ := ⟨Cmat * Einv, hdetM⟩
  have hEv3 : Einv *ᵥ v3 = ![0, 0, 1] := by
    ext i; fin_cases i <;>
      simp [Einv, v3, phi, psi, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ring
    · field_simp [hsqrt5_ne]; ring
  have hEv1 : Einv *ᵥ v1 = ![1, 0, 0] := by
    ext i; fin_cases i <;>
      simp [Einv, v1, phi, psi, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · field_simp [hsqrt5_ne]; ring
    · ring
  have hMv3 : (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v3 = y := by
    change (Cmat * Einv) *ᵥ v3 = y; rw [← Matrix.mulVec_mulVec, hEv3]
    ext i; fin_cases i <;> simp [Cmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hMv1 : (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v1 = s⁻¹ • ay := by
    change (Cmat * Einv) *ᵥ v1 = s⁻¹ • ay; rw [← Matrix.mulVec_mulVec, hEv1]
    ext i; fin_cases i <;> simp [Cmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨M, ?_⟩; rw [← coe_inv_eq_cofactorMatrix, hMv3]
  have hay : A *ᵥ y = s • ((M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v1) := by
    rw [hMv1, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  rw [hay, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, v1_dot_v1]
  exact ne_of_gt (mul_pos hs_pos n1_pos)

private lemma exists_conj_witness_int (F : Finset (SpecialLinearGroup (Fin 3) ℤ))
    (h1F : (1 : SpecialLinearGroup (Fin 3) ℤ) ∉ F) :
    ∃ w : SpecialLinearGroup (Fin 3) ℤ,
      ∀ g ∈ F, v1 ⬝ᵥ (toRealMat (w⁻¹ * g * w) *ᵥ v3) ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_sl3_int_forall_isMatrixPoly_ne_zero F
    (fun g M ↦ v1 ⬝ᵥ (cofactorMatrix M *ᵥ (toRealMat g *ᵥ (M *ᵥ v3))))
    (fun g _ ↦ isMatrixPoly_dot (fun i ↦ .const (v1 i))
      (isMatrixPoly_mulVec isMatrixPoly_cofactor
        (isMatrixPoly_mulVec (fun r s ↦ .const (toRealMat g r s))
          (isMatrixPoly_mulVec IsMatrixPoly.entry (fun k ↦ .const (v3 k))))))
    (fun g hg ↦ exists_conj_witness_real (fun h ↦ h1F (h ▸ hg)))
  refine ⟨w, fun g hg ↦ ?_⟩; have h := hw g hg
  change v1 ⬝ᵥ (cofactorMatrix (toRealMat w) *ᵥ (toRealMat g *ᵥ (toRealMat w *ᵥ v3))) ≠ 0 at h
  rwa [← toRealMat_inv_eq_cofactorMatrix, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← toRealMat_mul, ← toRealMat_mul] at h

private lemma toRealMat_mulVec_ne_zero (g : SpecialLinearGroup (Fin 3) ℤ) {u : Fin 3 → ℝ}
    (hu : u ≠ 0) : toRealMat g *ᵥ u ≠ 0 := fun h0 ↦
  hu (calc u = (toRealMat g⁻¹ * toRealMat g) *ᵥ u := by rw [toRealMat_inv_mul, Matrix.one_mulVec]
    _ = toRealMat g⁻¹ *ᵥ (toRealMat g *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h0, Matrix.mulVec_zero])

private lemma toRealMat_inv_transpose_mulVec_ne_zero (g : SpecialLinearGroup (Fin 3) ℤ)
    {u : Fin 3 → ℝ} (hu : u ≠ 0) : (toRealMat g⁻¹)ᵀ *ᵥ u ≠ 0 := fun h0 ↦
  hu (by
    have h1 : (toRealMat g)ᵀ * (toRealMat g⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, toRealMat_inv_mul, Matrix.transpose_one]
    calc u = ((toRealMat g)ᵀ * (toRealMat g⁻¹)ᵀ) *ᵥ u := by rw [h1, Matrix.one_mulVec]
      _ = (toRealMat g)ᵀ *ᵥ ((toRealMat g⁻¹)ᵀ *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero])

private lemma crossProduct_ne_zero_symm {u w : Fin 3 → ℝ} (h : crossProduct u w ≠ 0) :
    crossProduct w u ≠ 0 := fun hwu ↦ h (by rw [← cross_anticomm, hwu, neg_zero])

private lemma exists_general_position_family :
    ∀ N : ℕ, ∃ r : Fin N → SpecialLinearGroup (Fin 3) ℤ,
      (∀ i j : Fin N, i ≠ j →
        crossProduct (toRealMat (r i) *ᵥ v1) (toRealMat (r j) *ᵥ v1) ≠ 0) ∧
      (∀ i j : Fin N, i ≠ j →
        crossProduct ((toRealMat (r i)⁻¹)ᵀ *ᵥ v3) ((toRealMat (r j)⁻¹)ᵀ *ᵥ v3) ≠ 0) ∧
      (∀ i j k : Fin N, i < j → j < k →
        crossProduct ((toRealMat (r i)⁻¹)ᵀ *ᵥ v3) ((toRealMat (r j)⁻¹)ᵀ *ᵥ v3) ⬝ᵥ
          ((toRealMat (r k)⁻¹)ᵀ *ᵥ v3) ≠ 0)
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | N + 1 => by
    classical
    obtain ⟨r', hq', hn', htr'⟩ := exists_general_position_family N
    let Idx := (Fin N ⊕ Fin N) ⊕ {p : Fin N × Fin N // p.1 < p.2}
    let P : Idx → Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun idx M ↦ match idx with
      | Sum.inl (Sum.inl i) =>
          let c := crossProduct (toRealMat (r' i) *ᵥ v1) (M *ᵥ v1); c ⬝ᵥ c
      | Sum.inl (Sum.inr i) =>
          let c := crossProduct ((toRealMat (r' i)⁻¹)ᵀ *ᵥ v3) ((cofactorMatrix M)ᵀ *ᵥ v3); c ⬝ᵥ c
      | Sum.inr p =>
          crossProduct ((toRealMat (r' p.1.1)⁻¹)ᵀ *ᵥ v3)
            ((toRealMat (r' p.1.2)⁻¹)ᵀ *ᵥ v3) ⬝ᵥ ((cofactorMatrix M)ᵀ *ᵥ v3)
    obtain ⟨γ, hγ⟩ := exists_sl3_int_forall_isMatrixPoly_ne_zero (Finset.univ : Finset Idx) P
      (fun idx _ ↦ by
        rcases idx with (i | i) | p
        · exact isMatrixPoly_dot
            (isMatrixPoly_cross (fun _ ↦ .const _)
              (isMatrixPoly_mulVec IsMatrixPoly.entry (fun _ ↦ .const _)))
            (isMatrixPoly_cross (fun _ ↦ .const _)
              (isMatrixPoly_mulVec IsMatrixPoly.entry (fun _ ↦ .const _)))
        · exact isMatrixPoly_dot
            (isMatrixPoly_cross (fun _ ↦ .const _)
              (isMatrixPoly_mulVec (fun a b ↦ isMatrixPoly_cofactor b a) (fun _ ↦ .const _)))
            (isMatrixPoly_cross (fun _ ↦ .const _)
              (isMatrixPoly_mulVec (fun a b ↦ isMatrixPoly_cofactor b a) (fun _ ↦ .const _)))
        · exact isMatrixPoly_dot (fun _ ↦ .const _)
            (isMatrixPoly_mulVec (fun a b ↦ isMatrixPoly_cofactor b a) (fun _ ↦ .const _)))
      (fun idx _ ↦ by
        rcases idx with (i | i) | ⟨⟨i, j⟩, hij⟩
        · obtain ⟨b, hb, hcr⟩ :=
            exists_vec_crossProduct_ne_zero (toRealMat_mulVec_ne_zero (r' i) v1_ne_zero)
          obtain ⟨M, hM⟩ := exists_sl3_real_mulVec_eq v1_ne_zero hb
          exact ⟨M, by dsimp [P]; rw [hM]; exact ne_of_gt (dot_self_pos_of_ne_zero hcr)⟩
        · obtain ⟨b, hb, hcr⟩ := exists_vec_crossProduct_ne_zero
            (toRealMat_inv_transpose_mulVec_ne_zero (r' i) v3_ne_zero)
          obtain ⟨M, hM⟩ := exists_sl3_real_invTranspose_mulVec_eq v3_ne_zero hb
          exact ⟨M, by dsimp [P]; rw [hM]; exact ne_of_gt (dot_self_pos_of_ne_zero hcr)⟩
        · have hu := hn' i j (ne_of_lt hij)
          obtain ⟨M, hM⟩ := exists_sl3_real_invTranspose_mulVec_eq v3_ne_zero hu
          exact ⟨M, by dsimp [P]; rw [hM]; exact ne_of_gt (dot_self_pos_of_ne_zero hu)⟩)
    let r : Fin (N + 1) → SpecialLinearGroup (Fin 3) ℤ := Fin.snoc r' γ
    have hnew_fwd : ∀ i : Fin N,
        crossProduct (toRealMat (r' i) *ᵥ v1) (toRealMat γ *ᵥ v1) ≠ 0 := fun i h0 ↦ by
      have h := hγ (Sum.inl (Sum.inl i)) (Finset.mem_univ _)
      change crossProduct (toRealMat (r' i) *ᵥ v1) (toRealMat γ *ᵥ v1) ⬝ᵥ _ ≠ 0 at h
      rw [h0, zero_dotProduct] at h; exact h rfl
    have hnew_dual : ∀ i : Fin N,
        crossProduct ((toRealMat (r' i)⁻¹)ᵀ *ᵥ v3) ((toRealMat γ⁻¹)ᵀ *ᵥ v3) ≠ 0 := fun i h0 ↦ by
      have h := hγ (Sum.inl (Sum.inr i)) (Finset.mem_univ _)
      change crossProduct ((toRealMat (r' i)⁻¹)ᵀ *ᵥ v3) ((cofactorMatrix (toRealMat γ))ᵀ *ᵥ v3) ⬝ᵥ
        _ ≠ 0 at h
      rw [← toRealMat_inv_eq_cofactorMatrix, h0, zero_dotProduct] at h; exact h rfl
    have hnew_tr : ∀ i j : Fin N, i < j →
        crossProduct ((toRealMat (r' i)⁻¹)ᵀ *ᵥ v3) ((toRealMat (r' j)⁻¹)ᵀ *ᵥ v3) ⬝ᵥ
          ((toRealMat γ⁻¹)ᵀ *ᵥ v3) ≠ 0 := fun i j hij ↦ by
      have h := hγ (Sum.inr ⟨(i, j), hij⟩) (Finset.mem_univ _)
      change _ ⬝ᵥ ((cofactorMatrix (toRealMat γ))ᵀ *ᵥ v3) ≠ 0 at h
      rwa [← toRealMat_inv_eq_cofactorMatrix] at h
    have hpair : ∀ (f : SpecialLinearGroup (Fin 3) ℤ → Fin 3 → ℝ),
        (∀ i j : Fin N, i ≠ j → crossProduct (f (r' i)) (f (r' j)) ≠ 0) →
        (∀ i : Fin N, crossProduct (f (r' i)) (f γ) ≠ 0) →
        ∀ i j : Fin (N + 1), i ≠ j → crossProduct (f (r i)) (f (r j)) ≠ 0 := by
      intro f hf hnew i j hij
      by_cases hi : i = Fin.last N
      · subst hi; obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hij.symm
        simp only [r, Fin.snoc_last, Fin.snoc_castSucc]; exact crossProduct_ne_zero_symm (hnew j')
      · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
        by_cases hj : j = Fin.last N
        · subst hj; simp only [r, Fin.snoc_last, Fin.snoc_castSucc]; exact hnew i'
        · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj
          simp only [r, Fin.snoc_castSucc]; exact hf i' j' (fun h ↦ hij (congrArg Fin.castSucc h))
    refine ⟨r, hpair (fun g ↦ toRealMat g *ᵥ v1) hq' hnew_fwd,
      hpair (fun g ↦ (toRealMat g⁻¹)ᵀ *ᵥ v3) hn' hnew_dual, fun i j k hij hjk ↦ ?_⟩
    by_cases hk : k = Fin.last N
    · subst hk
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (lt_trans hij hjk))
      obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hjk)
      simp only [r, Fin.snoc_last, Fin.snoc_castSucc]
      exact hnew_tr i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
    · obtain ⟨k', rfl⟩ := Fin.eq_castSucc_of_ne_last hk
      have hj_lt : j < Fin.last N := lt_of_lt_of_le hjk (Fin.le_last _)
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (lt_trans hij hj_lt))
      obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hj_lt)
      simp only [r, Fin.snoc_castSucc]
      exact htr' i' j' k' (Fin.castSucc_lt_castSucc_iff.mp hij)
        (Fin.castSucc_lt_castSucc_iff.mp hjk)

/-! ### 4. Projective Distance, Disjoint Cones, and Bounded-Overlap Tubes -/

private lemma one_add_sum_pos {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 < 1 + ∑ x : ι, f x :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun x _ ↦ hf x)

private lemma lt_one_add_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) (i : ι) :
    f i < 1 + ∑ x : ι, f x := by
  have hle : f i ≤ ∑ x : ι, f x :=
    Finset.single_le_sum (fun x _ ↦ hf x) (Finset.mem_univ i)
  linarith

private noncomputable def normVec (x : Fin 3 → ℝ) : Fin 3 → ℝ := ‖x‖⁻¹ • x

private lemma normVec_smul_pos {c : ℝ} (hc : 0 < c) (x : Fin 3 → ℝ) :
    normVec (c • x) = normVec x := by
  simp only [normVec, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

private lemma normVec_smul_ne_zero {c : ℝ} (hc : c ≠ 0) (x : Fin 3 → ℝ) :
    normVec (c • x) = normVec x ∨ normVec (c • x) = -normVec x := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · right
    rw [show c • x = -((-c) • x) by simp,
      show normVec (-((-c) • x)) = -normVec ((-c) • x) by simp [normVec],
      normVec_smul_pos (neg_pos.mpr hneg)]
  · exact Or.inl (normVec_smul_pos hpos x)

private noncomputable def projDist (x y : Fin 3 → ℝ) : ℝ :=
  min ‖normVec x - normVec y‖ ‖normVec x + normVec y‖

private lemma projDist_nonneg (x y : Fin 3 → ℝ) : 0 ≤ projDist x y :=
  le_min (norm_nonneg _) (norm_nonneg _)

private lemma projDist_comm (x y : Fin 3 → ℝ) : projDist x y = projDist y x := by
  simp [projDist, norm_sub_rev, add_comm]

private lemma projDist_smul_left {c : ℝ} (hc : c ≠ 0) (x y : Fin 3 → ℝ) :
    projDist (c • x) y = projDist x y := by
  rcases normVec_smul_ne_zero hc x with h | h
  · rw [projDist, projDist, h]
  · have h1 : ‖-normVec x - normVec y‖ = ‖normVec x + normVec y‖ := by rw [← neg_add', norm_neg]
    have h2 : ‖-normVec x + normVec y‖ = ‖normVec x - normVec y‖ := by
      rw [show -normVec x + normVec y = -(normVec x - normVec y) by abel, norm_neg]
    rw [projDist, projDist, h, h1, h2, min_comm]

private lemma projDist_triangle (x y z : Fin 3 → ℝ) :
    projDist x z ≤ projDist x y + projDist y z := by
  let u := normVec x; let v := normVec y; let w := normVec z
  change min ‖u - w‖ ‖u + w‖ ≤ min ‖u - v‖ ‖u + v‖ + min ‖v - w‖ ‖v + w‖
  rcases le_total ‖u - v‖ ‖u + v‖ with h1 | h1 <;>
    rcases le_total ‖v - w‖ ‖v + w‖ with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    exact le_trans (min_le_left _ _) ((show u - w = (u - v) + (v - w) by abel) ▸
      norm_add_le (u - v) (v - w))
  · rw [min_eq_left h1, min_eq_right h2]
    exact le_trans (min_le_right _ _) ((show u + w = (u - v) + (v + w) by abel) ▸
      norm_add_le (u - v) (v + w))
  · rw [min_eq_right h1, min_eq_left h2]
    exact le_trans (min_le_right _ _) ((show u + w = (u + v) - (v - w) by abel) ▸
      norm_sub_le (u + v) (v - w))
  · rw [min_eq_right h1, min_eq_right h2]
    exact le_trans (min_le_left _ _) ((show u - w = (u + v) - (v + w) by abel) ▸
      norm_sub_le (u + v) (v + w))

private lemma projDist_pos_of_crossProduct_ne_zero {x y : Fin 3 → ℝ}
    (hcr : crossProduct x y ≠ 0) : 0 < projDist x y := by
  have hx : x ≠ 0 := fun h ↦ hcr (by simp [h])
  have hx_n : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  by_contra hle; push Not at hle
  rcases min_eq_iff.mp (le_antisymm hle (projDist_nonneg x y)) with ⟨h0, _⟩ | ⟨h0, _⟩
  · have hnv : normVec x = normVec y := sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hxy : x = (‖x‖ * ‖y‖⁻¹) • y := calc
      x = ‖x‖ • normVec x := by simp [normVec, smul_smul, mul_inv_cancel₀ hx_n]
      _ = ‖x‖ • normVec y := by rw [hnv]
      _ = (‖x‖ * ‖y‖⁻¹) • y := by simp [normVec, smul_smul]
    exact hcr (by rw [hxy, LinearMap.map_smul₂, cross_self, smul_zero])
  · have hnv : normVec x = -normVec y := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h0)
    have hxy : x = -(‖x‖ * ‖y‖⁻¹) • y := calc
      x = ‖x‖ • normVec x := by simp [normVec, smul_smul, mul_inv_cancel₀ hx_n]
      _ = ‖x‖ • (-normVec y) := by rw [hnv]
      _ = -(‖x‖ * ‖y‖⁻¹) • y := by simp [normVec, smul_smul, neg_smul]
    exact hcr (by rw [hxy, LinearMap.map_smul₂, cross_self, smul_zero])

private lemma projDist_add_le {p e : Fin 3 → ℝ} (hp : p ≠ 0) (he : ‖e‖ ≤ ‖p‖ / 2) :
    projDist (p + e) p ≤ (4 / ‖p‖) * ‖e‖ := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hpe_ge : ‖p‖ / 2 ≤ ‖p + e‖ := by
    have h := norm_sub_le (p + e) e; rw [add_sub_cancel_right] at h; linarith
  have hpe_pos : 0 < ‖p + e‖ := by linarith
  have hinv_le : ‖p + e‖⁻¹ ≤ 2 / ‖p‖ := by
    have h := inv_anti₀ (by positivity) hpe_ge; rwa [inv_div] at h
  have hdecomp : normVec (p + e) - normVec p =
      ‖p + e‖⁻¹ • e + (‖p + e‖⁻¹ - ‖p‖⁻¹) • p := by
    simp only [normVec, smul_add, sub_smul]; abel
  have hterm1 : ‖‖p + e‖⁻¹ • e‖ ≤ (2 / ‖p‖) * ‖e‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpe_pos.le)]
    exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg e)
  have hterm2 : ‖(‖p + e‖⁻¹ - ‖p‖⁻¹) • p‖ ≤ (2 / ‖p‖) * ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hid : (‖p + e‖⁻¹ - ‖p‖⁻¹) * ‖p‖ = (‖p‖ - ‖p + e‖) * ‖p + e‖⁻¹ := by
      field_simp [hp_pos.ne', hpe_pos.ne']
    have habs_prod : |‖p + e‖⁻¹ - ‖p‖⁻¹| * ‖p‖ = |‖p + e‖ - ‖p‖| * ‖p + e‖⁻¹ := by
      calc |‖p + e‖⁻¹ - ‖p‖⁻¹| * ‖p‖
          = |(‖p + e‖⁻¹ - ‖p‖⁻¹) * ‖p‖| := by rw [abs_mul, abs_of_pos hp_pos]
        _ = |(‖p‖ - ‖p + e‖) * ‖p + e‖⁻¹| := by rw [hid]
        _ = |‖p‖ - ‖p + e‖| * ‖p + e‖⁻¹ := by rw [abs_mul, abs_of_pos (inv_pos.mpr hpe_pos)]
        _ = |‖p + e‖ - ‖p‖| * ‖p + e‖⁻¹ := by rw [abs_sub_comm]
    have hndiff : |‖p + e‖ - ‖p‖| ≤ ‖e‖ := by simpa using abs_norm_sub_norm_le (p + e) p
    rw [habs_prod, mul_comm (2 / ‖p‖)]
    exact mul_le_mul hndiff hinv_le (inv_nonneg.mpr hpe_pos.le) (norm_nonneg e)
  calc projDist (p + e) p
      ≤ ‖normVec (p + e) - normVec p‖ := min_le_left _ _
    _ ≤ ‖‖p + e‖⁻¹ • e‖ + ‖(‖p + e‖⁻¹ - ‖p‖⁻¹) • p‖ := by rw [hdecomp]; exact norm_add_le _ _
    _ ≤ (2 / ‖p‖) * ‖e‖ + (2 / ‖p‖) * ‖e‖ := add_le_add hterm1 hterm2
    _ = (4 / ‖p‖) * ‖e‖ := by ring

private noncomputable def matBound (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  1 + ∑ p : Fin 3 × Fin 3, |M p.1 p.2|

private lemma matBound_pos (M : Matrix (Fin 3) (Fin 3) ℝ) : 0 < matBound M :=
  one_add_sum_pos _ fun _ ↦ abs_nonneg _

private lemma norm_mulVec_le_matBound (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ‖M *ᵥ x‖ ≤ matBound M * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt (matBound_pos M)) (norm_nonneg x))]
  intro i; rw [Real.norm_eq_abs]
  have hrow : ∑ j : Fin 3, |M i j| ≤ matBound M := by
    have hsub : ∑ j : Fin 3, |M i j| ≤ ∑ p : Fin 3 × Fin 3, |M p.1 p.2| := by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun a : Fin 3 ↦ ∑ b : Fin 3, |M a b|)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (M a b)) (Finset.mem_univ i)
    dsimp [matBound]; linarith
  calc |(M *ᵥ x) i| = |∑ j : Fin 3, M i j * x j| := rfl
    _ ≤ ∑ j : Fin 3, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 3, |M i j| * ‖x j‖ := by simp [abs_mul]
    _ ≤ ∑ j : Fin 3, |M i j| * ‖x‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ j : Fin 3, |M i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ matBound M * ‖x‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg x)

private lemma det_rows_eq_cross_dot (u v w : Fin 3 → ℝ) :
    Matrix.det (Matrix.of ![u, v, w]) = crossProduct u v ⬝ᵥ w := by
  rw [Matrix.det_fin_three]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

private noncomputable def invTriple {N : ℕ} (nrm : Fin N → Fin 3 → ℝ) (i j k : Fin N) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.det (Matrix.of ![nrm i, nrm j, nrm k]))⁻¹ •
    cofactorMatrix (Matrix.of ![nrm i, nrm j, nrm k])

private noncomputable def etaOf {N : ℕ} (nrm : Fin N → Fin 3 → ℝ) : ℝ :=
  (2 * (1 + ∑ p : Fin N × Fin N × Fin N, matBound (invTriple nrm p.1 p.2.1 p.2.2)))⁻¹

private lemma etaOf_pos {N : ℕ} (nrm : Fin N → Fin 3 → ℝ) : 0 < etaOf nrm :=
  inv_pos.mpr (mul_pos (by norm_num) (one_add_sum_pos _ fun _ ↦ le_of_lt (matBound_pos _)))

private lemma ncard_tube_le_two {N : ℕ} (nrm : Fin N → Fin 3 → ℝ)
    (htr : ∀ i j k : Fin N, i < j → j < k → crossProduct (nrm i) (nrm j) ⬝ᵥ nrm k ≠ 0)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ({j : Fin N | |nrm j ⬝ᵥ x| < etaOf nrm * ‖x‖}).ncard ≤ 2 := by
  classical
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hno_triple : ∀ i j k : Fin N, i < j → j < k →
      ¬ (|nrm i ⬝ᵥ x| < etaOf nrm * ‖x‖ ∧ |nrm j ⬝ᵥ x| < etaOf nrm * ‖x‖ ∧
         |nrm k ⬝ᵥ x| < etaOf nrm * ‖x‖) := by
    intro i j k hij hjk ⟨hi, hj, hk⟩
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![nrm i, nrm j, nrm k]
    have hdet : Matrix.det A ≠ 0 := by rw [det_rows_eq_cross_dot]; exact htr i j k hij hjk
    have hBA : invTriple nrm i j k * A = 1 := by
      change (Matrix.det A)⁻¹ • cofactorMatrix A * A = 1
      rw [smul_mul_assoc, cofactorMatrix_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    have hx_eq : x = invTriple nrm i j k *ᵥ (A *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    have hAx : ‖A *ᵥ x‖ ≤ etaOf nrm * ‖x‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt (etaOf_pos nrm)) hx_pos.le)]
      intro c; rw [Real.norm_eq_abs]; fin_cases c
      · simpa [A, Matrix.mulVec] using le_of_lt hi
      · simpa [A, Matrix.mulVec] using le_of_lt hj
      · simpa [A, Matrix.mulVec] using le_of_lt hk
    let D_sum := 1 + ∑ p : Fin N × Fin N × Fin N, matBound (invTriple nrm p.1 p.2.1 p.2.2)
    have hD_pos : 0 < D_sum := one_add_sum_pos _ fun _ ↦ le_of_lt (matBound_pos _)
    have hlt_D : matBound (invTriple nrm i j k) < D_sum :=
      lt_one_add_sum (fun p : Fin N × Fin N × Fin N ↦ matBound (invTriple nrm p.1 p.2.1 p.2.2))
        (fun _ ↦ le_of_lt (matBound_pos _)) (i, j, k)
    have hprod_lt : matBound (invTriple nrm i j k) * etaOf nrm < 1 / 2 := by
      change matBound (invTriple nrm i j k) * (2 * D_sum)⁻¹ < 1 / 2
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (mul_pos (by norm_num) hD_pos) (by norm_num)]
      linarith
    have hx_le : ‖x‖ ≤ (matBound (invTriple nrm i j k) * etaOf nrm) * ‖x‖ := calc
      ‖x‖ = ‖invTriple nrm i j k *ᵥ (A *ᵥ x)‖ := by rw [← hx_eq]
      _ ≤ matBound (invTriple nrm i j k) * ‖A *ᵥ x‖ := norm_mulVec_le_matBound _ _
      _ ≤ matBound (invTriple nrm i j k) * (etaOf nrm * ‖x‖) :=
          mul_le_mul_of_nonneg_left hAx (le_of_lt (matBound_pos _))
      _ = (matBound (invTriple nrm i j k) * etaOf nrm) * ‖x‖ := (mul_assoc _ _ _).symm
    linarith [(le_mul_iff_one_le_left hx_pos).mp hx_le]
  let T : Finset (Fin N) := Finset.univ.filter fun j ↦ |nrm j ⬝ᵥ x| < etaOf nrm * ‖x‖
  rw [show {j : Fin N | |nrm j ⬝ᵥ x| < etaOf nrm * ‖x‖} = (T : Set (Fin N)) by ext j; simp [T],
    Set.ncard_coe_finset]
  by_contra hgt; push Not at hgt
  have hc0 : 3 ≤ T.card := by omega
  have h0 : T.Nonempty := Finset.card_pos.mp (by omega)
  let i := T.min' h0; have hiT : i ∈ T := Finset.min'_mem T h0
  let T₁ := T.erase i
  have hc1 : T₁.card + 1 = T.card := Finset.card_erase_add_one hiT
  have h1 : T₁.Nonempty := Finset.card_pos.mp (by omega)
  let j := T₁.min' h1; have hjT₁ : j ∈ T₁ := Finset.min'_mem T₁ h1
  have hjT : j ∈ T := (Finset.mem_erase.mp hjT₁).2
  have hij : i < j := lt_of_le_of_ne (Finset.min'_le T j hjT) (Finset.mem_erase.mp hjT₁).1.symm
  let T₂ := T₁.erase j
  have hc2 : T₂.card + 1 = T₁.card := Finset.card_erase_add_one hjT₁
  have h2 : T₂.Nonempty := Finset.card_pos.mp (by omega)
  let k := T₂.min' h2; have hkT₂ : k ∈ T₂ := Finset.min'_mem T₂ h2
  have hkT₁ : k ∈ T₁ := (Finset.mem_erase.mp hkT₂).2
  have hkT : k ∈ T := (Finset.mem_erase.mp hkT₁).2
  have hjk : j < k := lt_of_le_of_ne (Finset.min'_le T₁ k hkT₁) (Finset.mem_erase.mp hkT₂).1.symm
  exact hno_triple i j k hij hjk
    ⟨(Finset.mem_filter.mp hiT).2, (Finset.mem_filter.mp hjT).2, (Finset.mem_filter.mp hkT).2⟩

private noncomputable def deltaOf {N : ℕ} (q : Fin N → Fin 3 → ℝ) : ℝ :=
  (2 * (1 + ∑ p : Fin N × Fin N, (projDist (q p.1) (q p.2))⁻¹))⁻¹

private lemma deltaOf_pos {N : ℕ} (q : Fin N → Fin 3 → ℝ) : 0 < deltaOf q :=
  inv_pos.mpr (mul_pos (by norm_num)
    (one_add_sum_pos _ fun _ ↦ inv_nonneg.mpr (projDist_nonneg _ _)))

private lemma pairwise_disjoint_cones {N : ℕ} (q : Fin N → Fin 3 → ℝ)
    (hq : ∀ i j : Fin N, i ≠ j → crossProduct (q i) (q j) ≠ 0) (x₀ : Fin 3 → ℝ) :
    Pairwise fun i j : Fin N ↦
      Disjoint
        {γ : SpecialLinearGroup (Fin 3) ℤ | projDist (toRealMat γ *ᵥ x₀) (q i) < deltaOf q}
        {γ : SpecialLinearGroup (Fin 3) ℤ | projDist (toRealMat γ *ᵥ x₀) (q j) < deltaOf q} := by
  intro i j hij; rw [Set.disjoint_left]; intro γ hγi hγj
  have hd_pos : 0 < projDist (q i) (q j) := projDist_pos_of_crossProduct_ne_zero (hq i j hij)
  let S_sum := 1 + ∑ p : Fin N × Fin N, (projDist (q p.1) (q p.2))⁻¹
  have hS_pos : 0 < S_sum := one_add_sum_pos _ fun _ ↦ inv_nonneg.mpr (projDist_nonneg _ _)
  have hlt_S : (projDist (q i) (q j))⁻¹ < S_sum :=
    lt_one_add_sum (fun p : Fin N × Fin N ↦ (projDist (q p.1) (q p.2))⁻¹)
      (fun _ ↦ inv_nonneg.mpr (projDist_nonneg _ _)) (i, j)
  have h2delta_lt : 2 * deltaOf q < projDist (q i) (q j) := by
    change 2 * (2 * S_sum)⁻¹ < projDist (q i) (q j)
    rw [← div_eq_mul_inv, div_lt_iff₀ (mul_pos (by norm_num) hS_pos)]
    nlinarith [mul_inv_cancel₀ hd_pos.ne']
  have htri : projDist (q i) (q j) ≤
      projDist (toRealMat γ *ᵥ x₀) (q i) + projDist (toRealMat γ *ᵥ x₀) (q j) := by
    rw [projDist_comm (toRealMat γ *ᵥ x₀) (q i)]
    exact projDist_triangle (q i) (toRealMat γ *ᵥ x₀) (q j)
  change projDist (toRealMat γ *ᵥ x₀) (q i) < deltaOf q at hγi
  change projDist (toRealMat γ *ᵥ x₀) (q j) < deltaOf q at hγj
  linarith

/-! ### 5. Hyperbolic Dynamics of $h_0$ and Powers' Property for $\mathrm{SL}(3, \mathbb{Z})$ -/

private def h0 : SpecialLinearGroup (Fin 3) ℤ :=
  transvection (by decide : (0 : Fin 3) ≠ 1) 1 * transvection (by decide : (1 : Fin 3) ≠ 0) 1

private lemma toRealMat_h0_eq : toRealMat h0 = !![2, 1, 0; 1, 1, 0; 0, 0, 1] := by
  rw [h0, toRealMat_mul]; unfold toRealMat
  rw [map_transvection, map_transvection, transvection_coe, transvection_coe]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply]

private lemma two_lt_lam1 : 2 < lam1 := by dsimp [lam1]; linarith [two_lt_sqrt5]

private lemma lam1_pos : 0 < lam1 := by linarith [two_lt_lam1]

private lemma lam3_pos : 0 < lam3 := by dsimp [lam3]; linarith [sqrt5_lt_three]

private lemma lam3_lt_one : lam3 < 1 := by dsimp [lam3]; linarith [two_lt_sqrt5]

private lemma three_lt_n1 : 3 < n1 := by dsimp [n1]; linarith [two_lt_sqrt5]

private lemma one_lt_n3 : 1 < n3 := by dsimp [n3]; linarith [sqrt5_lt_three]

private lemma n3_lt_two : n3 < 2 := by dsimp [n3]; linarith [two_lt_sqrt5]

private lemma lam1_inv_lt_half : lam1⁻¹ < 1 / 2 := by
  rw [← one_div, div_lt_div_iff₀ lam1_pos (by norm_num : (0 : ℝ) < 2)]; linarith [two_lt_lam1]

private lemma lam3_div_lam1_lt_half : lam3 / lam1 < 1 / 2 := by
  rw [div_eq_mul_inv]
  calc lam3 * lam1⁻¹ < 1 * (1 / 2) :=
      mul_lt_mul'' lam3_lt_one lam1_inv_lt_half lam3_pos.le (inv_nonneg.mpr lam1_pos.le)
    _ = 1 / 2 := one_mul _

private lemma succ_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast [pow_succ]; linarith

private lemma pow_le_inv_succ {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (n : ℕ) :
    a ^ n ≤ ((n : ℝ) + 1)⁻¹ := calc
  a ^ n ≤ ((1 : ℝ) / 2) ^ n := pow_le_pow_left₀ ha0 ha n
  _ = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
  _ ≤ ((n : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (succ_le_two_pow n)

private lemma vec_eq_eigen_sum (x : Fin 3 → ℝ) :
    x = ((v1 ⬝ᵥ x) / n1) • v1 + (v2 ⬝ᵥ x) • v2 + ((v3 ⬝ᵥ x) / n3) • v3 := by
  have hprod : n1 * n3 = 5 := by dsimp [n1, n3]; nlinarith [sqrt5_sq]
  have hn1_inv : n1⁻¹ = n3 / 5 := by field_simp [n1_pos.ne']; linarith
  have hn3_inv : n3⁻¹ = n1 / 5 := by field_simp [n3_pos.ne']; linarith
  simp only [div_eq_mul_inv, hn1_inv, hn3_inv]; ext i; fin_cases i
  · simp [v1, v2, v3, phi, psi, n1, n3, dotProduct, Fin.sum_univ_three]
    ring_nf; rw [sqrt5_sq]; ring
  · simp [v1, v2, v3, phi, psi, n1, n3, dotProduct, Fin.sum_univ_three]
    ring_nf; rw [sqrt5_sq]; ring
  · simp [v1, v2, v3, dotProduct, Fin.sum_univ_three]

private lemma toRealMat_h0_mulVec_v1 : toRealMat h0 *ᵥ v1 = lam1 • v1 := by
  rw [toRealMat_h0_eq]; ext i; fin_cases i <;>
    simp [v1, phi, lam1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> nlinarith [sqrt5_sq]

private lemma toRealMat_h0_mulVec_v2 : toRealMat h0 *ᵥ v2 = (1 : ℝ) • v2 := by
  rw [toRealMat_h0_eq]; ext i; fin_cases i <;>
    simp [v2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma toRealMat_h0_mulVec_v3 : toRealMat h0 *ᵥ v3 = lam3 • v3 := by
  rw [toRealMat_h0_eq]; ext i; fin_cases i <;>
    simp [v3, psi, lam3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> nlinarith [sqrt5_sq]

private lemma toRealMat_h0_inv_mulVec_v1 : toRealMat h0⁻¹ *ᵥ v1 = lam3 • v1 := by
  rw [toRealMat_inv_eq_cofactorMatrix, toRealMat_h0_eq]; ext i; fin_cases i <;>
    simp [cofactorMatrix, v1, phi, lam3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [sqrt5_sq]

private lemma toRealMat_h0_inv_mulVec_v2 : toRealMat h0⁻¹ *ᵥ v2 = (1 : ℝ) • v2 := by
  rw [toRealMat_inv_eq_cofactorMatrix, toRealMat_h0_eq]; ext i; fin_cases i <;>
    simp [cofactorMatrix, v2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num

private lemma toRealMat_h0_inv_mulVec_v3 : toRealMat h0⁻¹ *ᵥ v3 = lam1 • v3 := by
  rw [toRealMat_inv_eq_cofactorMatrix, toRealMat_h0_eq]; ext i; fin_cases i <;>
    simp [cofactorMatrix, v3, psi, lam1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [sqrt5_sq]

private lemma pow_mulVec_eigenvector {M : Matrix (Fin 3) (Fin 3) ℝ} {v : Fin 3 → ℝ} {μ : ℝ}
    (h : M *ᵥ v = μ • v) (n : ℕ) : M ^ n *ᵥ v = (μ ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]

private lemma abs_v1_dot_le (u : Fin 3 → ℝ) : |v1 ⬝ᵥ u| ≤ 4 * ‖u‖ := by
  have hphi_pos : 0 < phi := by dsimp [phi]; linarith [two_lt_sqrt5]
  have hphi_le : phi ≤ 3 := by dsimp [phi]; linarith [sqrt5_lt_three]
  have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
  have h1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1
  rw [show v1 ⬝ᵥ u = phi * u 0 + u 1 by simp [v1, dotProduct, Fin.sum_univ_three]]
  calc |phi * u 0 + u 1| ≤ |phi * u 0| + |u 1| := abs_add_le _ _
    _ = phi * |u 0| + |u 1| := by rw [abs_mul, abs_of_pos hphi_pos]
    _ ≤ 3 * ‖u‖ + ‖u‖ := add_le_add (mul_le_mul hphi_le h0 (abs_nonneg _) (by norm_num)) h1
    _ = 4 * ‖u‖ := by ring

private lemma abs_v2_dot_le (u : Fin 3 → ℝ) : |v2 ⬝ᵥ u| ≤ ‖u‖ := by
  rw [show v2 ⬝ᵥ u = u 2 by simp [v2, dotProduct, Fin.sum_univ_three]]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm u 2

private lemma abs_v3_dot_le (u : Fin 3 → ℝ) : |v3 ⬝ᵥ u| ≤ 2 * ‖u‖ := by
  have hpsi_abs : |psi| ≤ 1 := by
    rw [abs_le]; dsimp [psi]; constructor <;> linarith [two_lt_sqrt5, sqrt5_lt_three]
  have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
  have h1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1
  rw [show v3 ⬝ᵥ u = psi * u 0 + u 1 by simp [v3, dotProduct, Fin.sum_univ_three]]
  calc |psi * u 0 + u 1| ≤ |psi * u 0| + |u 1| := abs_add_le _ _
    _ = |psi| * |u 0| + |u 1| := by rw [abs_mul]
    _ ≤ 1 * ‖u‖ + ‖u‖ := by nlinarith [abs_nonneg (u 0)]
    _ = 2 * ‖u‖ := by ring

private lemma norm_v2_le_one : ‖v2‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; fin_cases i <;> simp [v2]

private lemma norm_v3_le_one : ‖v3‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; fin_cases i
  · change |psi| ≤ 1
    rw [abs_le]; dsimp [psi]; constructor <;> linarith [two_lt_sqrt5, sqrt5_lt_three]
  · simp [v3]
  · simp [v3]

private noncomputable def hypThresh (A : Matrix (Fin 3) (Fin 3) ℝ) (K₀ δ₁ : ℝ) : ℝ :=
  let α₀ := (v1 ⬝ᵥ (A *ᵥ v3)) / n1
  let C₁ := 4 * K₀ * (‖A *ᵥ v1‖ + ‖A *ᵥ v2‖) + 1
  4 * C₁ / |α₀| + 2 * C₁ + 6 * (‖A *ᵥ v3‖ + 1) / (|α₀| * δ₁)

private lemma hypThresh_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) {K₀ δ₁ : ℝ}
    (hK₀ : 0 ≤ K₀) (hδ₁ : 0 ≤ δ₁) : 0 ≤ hypThresh A K₀ δ₁ := by
  dsimp [hypThresh]; positivity

private lemma hyperbolic_conj_contraction {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : v1 ⬝ᵥ (A *ᵥ v3) ≠ 0) {K₀ δ₁ : ℝ} (hK₀ : 0 < K₀) (hδ₁ : 0 < δ₁)
    {n : ℕ} (hn : hypThresh A K₀ δ₁ ≤ (n : ℝ) + 1)
    {y : Fin 3 → ℝ} (hy3 : v3 ⬝ᵥ y ≠ 0) (hy_cone : ‖y‖ ≤ K₀ * |v3 ⬝ᵥ y|) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∃ e : Fin 3 → ℝ, ‖e‖ ≤ δ₁ ∧
      toRealMat h0 ^ n *ᵥ (A *ᵥ (toRealMat h0⁻¹ ^ n *ᵥ y)) = κ • (v1 + e) := by
  let α₀ := (v1 ⬝ᵥ (A *ᵥ v3)) / n1
  have hα₀_pos : 0 < |α₀| := abs_pos.mpr (div_ne_zero hA n1_pos.ne')
  let C₁ := 4 * K₀ * (‖A *ᵥ v1‖ + ‖A *ᵥ v2‖) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let c₁ := (v1 ⬝ᵥ y) / n1; let c₂ := v2 ⬝ᵥ y; let c₃ := (v3 ⬝ᵥ y) / n3
  have hc₃_ne : c₃ ≠ 0 := div_ne_zero hy3 n3_pos.ne'
  have hc₃_abs_ge : |v3 ⬝ᵥ y| / 2 ≤ |c₃| := by
    dsimp [c₃]; rw [abs_div, abs_of_pos n3_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) n3_pos (le_of_lt n3_lt_two)
  have hc₁_div : |c₁ / c₃| ≤ 4 * K₀ := by
    have hc₁_le : |c₁| ≤ 2 * ‖y‖ := by
      dsimp [c₁]; rw [abs_div, abs_of_pos n1_pos, div_le_iff₀ n1_pos]
      nlinarith [abs_v1_dot_le y, three_lt_n1, norm_nonneg y]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hc₃_ne)]; nlinarith [hc₃_abs_ge, hy_cone]
  have hc₂_div : |c₂ / c₃| ≤ 4 * K₀ := by
    have hc₂_le : |c₂| ≤ 2 * ‖y‖ := by linarith [abs_v2_dot_le y, norm_nonneg y]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hc₃_ne)]; nlinarith [hc₃_abs_ge, hy_cone]
  have hlam1n_ne : lam1 ^ n ≠ 0 := pow_ne_zero n lam1_pos.ne'
  have hy_in : toRealMat h0⁻¹ ^ n *ᵥ y =
      (lam1 ^ n * c₃) • (v3 + ((lam3 / lam1) ^ n * (c₁ / c₃)) • v1 +
        ((lam1⁻¹) ^ n * (c₂ / c₃)) • v2) := by
    conv_lhs => rw [vec_eq_eigen_sum y]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul,
      pow_mulVec_eigenvector toRealMat_h0_inv_mulVec_v1,
      pow_mulVec_eigenvector toRealMat_h0_inv_mulVec_v2,
      pow_mulVec_eigenvector toRealMat_h0_inv_mulVec_v3, one_pow, smul_add, smul_smul, mul_one]
    have h1 : lam1 ^ n * c₃ * ((lam3 / lam1) ^ n * (c₁ / c₃)) = c₁ * lam3 ^ n := by
      rw [div_pow]; field_simp [hlam1n_ne, hc₃_ne]
    have h2 : lam1 ^ n * c₃ * ((lam1⁻¹) ^ n * (c₂ / c₃)) = c₂ := by
      rw [inv_pow]; field_simp [hlam1n_ne, hc₃_ne]
    have h3 : c₃ * lam1 ^ n = lam1 ^ n * c₃ := mul_comm _ _
    dsimp [c₁, c₂, c₃] at h1 h2 h3 ⊢; rw [h1, h2, h3]; abel
  let r_in := ((lam3 / lam1) ^ n * (c₁ / c₃)) • (A *ᵥ v1) +
    ((lam1⁻¹) ^ n * (c₂ / c₃)) • (A *ᵥ v2)
  have hAy : A *ᵥ (toRealMat h0⁻¹ ^ n *ᵥ y) = (lam1 ^ n * c₃) • (A *ᵥ v3 + r_in) := by
    rw [hy_in, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    congr 1; dsimp [r_in]; abel
  have hp1 : (lam3 / lam1) ^ n ≤ ((n : ℝ) + 1)⁻¹ :=
    pow_le_inv_succ (div_nonneg lam3_pos.le lam1_pos.le) (le_of_lt lam3_div_lam1_lt_half) n
  have hp2 : (lam1⁻¹) ^ n ≤ ((n : ℝ) + 1)⁻¹ :=
    pow_le_inv_succ (inv_nonneg.mpr lam1_pos.le) (le_of_lt lam1_inv_lt_half) n
  have hr_in_norm : ‖r_in‖ ≤ C₁ * ((n : ℝ) + 1)⁻¹ := by
    have ht1 : ‖((lam3 / lam1) ^ n * (c₁ / c₃)) • (A *ᵥ v1)‖ ≤
        ((n : ℝ) + 1)⁻¹ * (4 * K₀ * ‖A *ᵥ v1‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg (div_nonneg lam3_pos.le lam1_pos.le) n), mul_assoc]
      exact mul_le_mul hp1 (mul_le_mul_of_nonneg_right hc₁_div (norm_nonneg _))
        (by positivity) (by positivity)
    have ht2 : ‖((lam1⁻¹) ^ n * (c₂ / c₃)) • (A *ᵥ v2)‖ ≤
        ((n : ℝ) + 1)⁻¹ * (4 * K₀ * ‖A *ᵥ v2‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr lam1_pos.le) n), mul_assoc]
      exact mul_le_mul hp2 (mul_le_mul_of_nonneg_right hc₂_div (norm_nonneg _))
        (by positivity) (by positivity)
    calc ‖r_in‖ ≤ ‖((lam3 / lam1) ^ n * (c₁ / c₃)) • (A *ᵥ v1)‖ +
          ‖((lam1⁻¹) ^ n * (c₂ / c₃)) • (A *ᵥ v2)‖ := norm_add_le _ _
      _ ≤ ((n : ℝ) + 1)⁻¹ * (4 * K₀ * ‖A *ᵥ v1‖) +
          ((n : ℝ) + 1)⁻¹ * (4 * K₀ * ‖A *ᵥ v2‖) := add_le_add ht1 ht2
      _ ≤ C₁ * ((n : ℝ) + 1)⁻¹ := by dsimp [C₁]; nlinarith [inv_pos.mpr hn_pos]
  have hn_part1 : 2 * C₁ ≤ (n : ℝ) + 1 := by
    have : 0 ≤ 4 * C₁ / |α₀| + 6 * (‖A *ᵥ v3‖ + 1) / (|α₀| * δ₁) := by positivity
    dsimp [hypThresh, α₀, C₁] at hn; linarith
  have hn_part2 : 4 * C₁ / |α₀| ≤ (n : ℝ) + 1 := by
    have : 0 ≤ 2 * C₁ + 6 * (‖A *ᵥ v3‖ + 1) / (|α₀| * δ₁) := by positivity
    dsimp [hypThresh, α₀, C₁] at hn; linarith
  have hn_part3 : 6 * (‖A *ᵥ v3‖ + 1) / (|α₀| * δ₁) ≤ (n : ℝ) + 1 := by
    have : 0 ≤ 4 * C₁ / |α₀| + 2 * C₁ := by positivity
    dsimp [hypThresh, α₀, C₁] at hn; linarith
  have hr_in_le_one : ‖r_in‖ ≤ 1 := by
    have : C₁ * ((n : ℝ) + 1)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    linarith
  let u := A *ᵥ v3 + r_in
  let α₁ := (v1 ⬝ᵥ u) / n1; let α₂ := v2 ⬝ᵥ u; let α₃ := (v3 ⬝ᵥ u) / n3
  have hα₁_sub : |α₁ - α₀| ≤ |α₀| / 2 := by
    rw [show α₁ - α₀ = (v1 ⬝ᵥ r_in) / n1 by
      dsimp [α₁, α₀, u]; rw [dotProduct_add, add_div, add_sub_cancel_left],
      abs_div, abs_of_pos n1_pos]
    have hv1r : |v1 ⬝ᵥ r_in| / n1 ≤ 2 * ‖r_in‖ := by
      rw [div_le_iff₀ n1_pos]; nlinarith [abs_v1_dot_le r_in, three_lt_n1, norm_nonneg r_in]
    have h2C : 2 * C₁ * ((n : ℝ) + 1)⁻¹ ≤ |α₀| / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hn_pos (by norm_num)]
      rw [div_le_iff₀ hα₀_pos] at hn_part2; nlinarith
    nlinarith [hr_in_norm]
  have hα₁_ge : |α₀| / 2 ≤ |α₁| := by
    have h := abs_sub_abs_le_abs_sub α₀ α₁; rw [abs_sub_comm] at h; linarith
  have hα₁_pos : 0 < |α₁| := by linarith
  have hα₁_ne : α₁ ≠ 0 := abs_pos.mp hα₁_pos
  have hu_norm : ‖u‖ ≤ ‖A *ᵥ v3‖ + 1 := by linarith [norm_add_le (A *ᵥ v3) r_in]
  have hα₂_le : |α₂| ≤ ‖A *ᵥ v3‖ + 1 := le_trans (abs_v2_dot_le u) hu_norm
  have hα₃_le : |α₃| ≤ 2 * (‖A *ᵥ v3‖ + 1) := by
    dsimp [α₃]; rw [abs_div, abs_of_pos n3_pos, div_le_iff₀ n3_pos]
    nlinarith [abs_v3_dot_le u, one_lt_n3, norm_nonneg u]
  let e := ((lam1⁻¹) ^ n * (α₂ / α₁)) • v2 + ((lam3 / lam1) ^ n * (α₃ / α₁)) • v3
  have hout : toRealMat h0 ^ n *ᵥ u = (lam1 ^ n * α₁) • (v1 + e) := by
    conv_lhs => rw [vec_eq_eigen_sum u]
    dsimp only [e]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul,
      pow_mulVec_eigenvector toRealMat_h0_mulVec_v1,
      pow_mulVec_eigenvector toRealMat_h0_mulVec_v2,
      pow_mulVec_eigenvector toRealMat_h0_mulVec_v3, one_pow, smul_add, smul_smul, mul_one]
    have h1 : α₁ * lam1 ^ n = lam1 ^ n * α₁ := mul_comm _ _
    have h2 : lam1 ^ n * α₁ * ((lam1⁻¹) ^ n * (α₂ / α₁)) = α₂ := by
      rw [inv_pow]; field_simp [hlam1n_ne, hα₁_ne]
    have h3 : lam1 ^ n * α₁ * ((lam3 / lam1) ^ n * (α₃ / α₁)) = α₃ * lam3 ^ n := by
      rw [div_pow]; field_simp [hlam1n_ne, hα₁_ne]
    dsimp [α₁, α₂, α₃] at h1 h2 h3 ⊢; rw [h1, h2, h3]; abel
  have he_le : ‖e‖ ≤ δ₁ := by
    have hd2 : |α₂ / α₁| ≤ 2 * (‖A *ᵥ v3‖ + 1) / |α₀| := by
      rw [abs_div, div_le_div_iff₀ hα₁_pos hα₀_pos]
      nlinarith [hα₁_ge, hα₂_le, norm_nonneg (A *ᵥ v3)]
    have hd3 : |α₃ / α₁| ≤ 4 * (‖A *ᵥ v3‖ + 1) / |α₀| := by
      rw [abs_div, div_le_div_iff₀ hα₁_pos hα₀_pos]
      nlinarith [hα₁_ge, hα₃_le, norm_nonneg (A *ᵥ v3)]
    have ht1 : ‖((lam1⁻¹) ^ n * (α₂ / α₁)) • v2‖ ≤
        ((n : ℝ) + 1)⁻¹ * (2 * (‖A *ᵥ v3‖ + 1) / |α₀|) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr lam1_pos.le) n)]
      have := mul_le_mul hp2 hd2 (abs_nonneg _) (inv_nonneg.mpr hn_pos.le)
      linarith [mul_le_mul_of_nonneg_left norm_v2_le_one
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr lam1_pos.le) n) (abs_nonneg (α₂ / α₁)))]
    have ht2 : ‖((lam3 / lam1) ^ n * (α₃ / α₁)) • v3‖ ≤
        ((n : ℝ) + 1)⁻¹ * (4 * (‖A *ᵥ v3‖ + 1) / |α₀|) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg (div_nonneg lam3_pos.le lam1_pos.le) n)]
      have := mul_le_mul hp1 hd3 (abs_nonneg _) (inv_nonneg.mpr hn_pos.le)
      linarith [mul_le_mul_of_nonneg_left norm_v3_le_one (mul_nonneg
        (pow_nonneg (div_nonneg lam3_pos.le lam1_pos.le) n) (abs_nonneg (α₃ / α₁)))]
    have hsum_le : ((n : ℝ) + 1)⁻¹ * (6 * (‖A *ᵥ v3‖ + 1) / |α₀|) ≤ δ₁ := by
      rw [div_le_iff₀ (mul_pos hα₀_pos hδ₁)] at hn_part3
      rw [inv_mul_le_iff₀ hn_pos, div_le_iff₀ hα₀_pos]; linarith
    calc ‖e‖ ≤ ‖((lam1⁻¹) ^ n * (α₂ / α₁)) • v2‖ +
          ‖((lam3 / lam1) ^ n * (α₃ / α₁)) • v3‖ := norm_add_le _ _
      _ ≤ ((n : ℝ) + 1)⁻¹ * (2 * (‖A *ᵥ v3‖ + 1) / |α₀|) +
          ((n : ℝ) + 1)⁻¹ * (4 * (‖A *ᵥ v3‖ + 1) / |α₀|) := add_le_add ht1 ht2
      _ = ((n : ℝ) + 1)⁻¹ * (6 * (‖A *ᵥ v3‖ + 1) / |α₀|) := by ring
      _ ≤ δ₁ := hsum_le
  refine ⟨(lam1 ^ n * c₃) * (lam1 ^ n * α₁),
    mul_ne_zero (mul_ne_zero hlam1n_ne hc₃_ne) (mul_ne_zero hlam1n_ne hα₁_ne), e, he_le, ?_⟩
  rw [hAy, Matrix.mulVec_smul, hout, smul_smul]

private lemma transpose_mulVec_dot (M : Matrix (Fin 3) (Fin 3) ℝ) (u x : Fin 3 → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

private lemma toRealMat_conj_act (r w g γ : SpecialLinearGroup (Fin 3) ℤ) (n : ℕ)
    (x₀ : Fin 3 → ℝ) :
    toRealMat ((r * h0 ^ n * w⁻¹) * g * (r * h0 ^ n * w⁻¹)⁻¹ * γ) *ᵥ x₀ =
      toRealMat r *ᵥ (toRealMat h0 ^ n *ᵥ
        (toRealMat (w⁻¹ * g * w) *ᵥ
          (toRealMat h0⁻¹ ^ n *ᵥ (toRealMat r⁻¹ *ᵥ (toRealMat γ *ᵥ x₀))))) := by
  have hinv : (r * h0 ^ n * w⁻¹)⁻¹ = w * ((h0⁻¹) ^ n * r⁻¹) :=
    inv_eq_of_mul_eq_one_right <| calc
      (r * h0 ^ n * w⁻¹) * (w * ((h0⁻¹) ^ n * r⁻¹))
          = (r * h0 ^ n) * (w⁻¹ * (w * ((h0⁻¹) ^ n * r⁻¹))) := by simp only [mul_assoc]
        _ = r * (h0 ^ n * ((h0⁻¹) ^ n * r⁻¹)) := by rw [inv_mul_cancel_left, mul_assoc]
        _ = r * r⁻¹ := by rw [inv_pow, mul_inv_cancel_left]
        _ = 1 := mul_inv_cancel r
  have hgrp : (r * h0 ^ n * w⁻¹) * g * (r * h0 ^ n * w⁻¹)⁻¹ * γ =
      r * (h0 ^ n * ((w⁻¹ * g * w) * ((h0⁻¹) ^ n * (r⁻¹ * γ)))) := by
    rw [hinv]; simp only [mul_assoc]
  rw [hgrp,
    toRealMat_mul r, ← Matrix.mulVec_mulVec,
    toRealMat_mul (h0 ^ n), ← Matrix.mulVec_mulVec, toRealMat_pow h0 n,
    toRealMat_mul (w⁻¹ * g * w), ← Matrix.mulVec_mulVec,
    toRealMat_mul ((h0⁻¹) ^ n), ← Matrix.mulVec_mulVec, toRealMat_pow h0⁻¹ n,
    toRealMat_mul r⁻¹, ← Matrix.mulVec_mulVec]

private lemma exists_conjugate_family_for_N (F : Finset (SpecialLinearGroup (Fin 3) ℤ))
    (h1F : (1 : SpecialLinearGroup (Fin 3) ℤ) ∉ F) (N : ℕ) (hN : 1 ≤ N) :
    ∃ s : Fin N → SpecialLinearGroup (Fin 3) ℤ, ∀ g ∈ F,
      ‖(N : ℂ)⁻¹ • ∑ j : Fin N,
        PaperLib.leftRegular (SpecialLinearGroup (Fin 3) ℤ) (s j * g * (s j)⁻¹)‖ ≤
        (Real.sqrt (2 : ℕ) + 1) / Real.sqrt N := by
  obtain ⟨w, hw⟩ := exists_conj_witness_int F h1F
  obtain ⟨r, hq_cr, _, htr⟩ := exists_general_position_family N
  let q : Fin N → Fin 3 → ℝ := fun j ↦ toRealMat (r j) *ᵥ v1
  let nrm : Fin N → Fin 3 → ℝ := fun j ↦ (toRealMat (r j)⁻¹)ᵀ *ᵥ v3
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num [x₀] at this
  obtain ⟨δ, hδ, hdisj⟩ : ∃ δ : ℝ, 0 < δ ∧ Pairwise fun i j : Fin N ↦
      Disjoint {γ : SpecialLinearGroup (Fin 3) ℤ | projDist (toRealMat γ *ᵥ x₀) (q i) < δ}
               {γ : SpecialLinearGroup (Fin 3) ℤ | projDist (toRealMat γ *ᵥ x₀) (q j) < δ} :=
    ⟨deltaOf q, deltaOf_pos q, pairwise_disjoint_cones q hq_cr x₀⟩
  obtain ⟨η, hη, hoverlap⟩ : ∃ η : ℝ, 0 < η ∧ ∀ γ : SpecialLinearGroup (Fin 3) ℤ,
      ({j : Fin N | |nrm j ⬝ᵥ (toRealMat γ *ᵥ x₀)| < η * ‖toRealMat γ *ᵥ x₀‖}).ncard ≤ 2 :=
    ⟨etaOf nrm, etaOf_pos nrm,
      fun γ ↦ ncard_tube_le_two nrm htr (toRealMat_mulVec_ne_zero γ hx₀_ne)⟩
  obtain ⟨R_inv, hR_inv_pos, hR_inv⟩ :
      ∃ R_inv : ℝ, 0 < R_inv ∧ ∀ j : Fin N, matBound (toRealMat (r j)⁻¹) ≤ R_inv :=
    ⟨1 + ∑ j : Fin N, matBound (toRealMat (r j)⁻¹),
      one_add_sum_pos _ fun _ ↦ le_of_lt (matBound_pos _),
      fun j ↦ le_of_lt (lt_one_add_sum (fun i : Fin N ↦ matBound (toRealMat (r i)⁻¹))
        (fun _ ↦ le_of_lt (matBound_pos _)) j)⟩
  obtain ⟨M_fwd, hM_fwd_pos, hM_fwd⟩ :
      ∃ M_fwd : ℝ, 0 < M_fwd ∧ ∀ j : Fin N, matBound (toRealMat (r j)) ≤ M_fwd :=
    ⟨1 + ∑ j : Fin N, matBound (toRealMat (r j)),
      one_add_sum_pos _ fun _ ↦ le_of_lt (matBound_pos _),
      fun j ↦ le_of_lt (lt_one_add_sum (fun i : Fin N ↦ matBound (toRealMat (r i)))
        (fun _ ↦ le_of_lt (matBound_pos _)) j)⟩
  obtain ⟨Q_inv, hQ_inv_pos, hQ_inv⟩ :
      ∃ Q_inv : ℝ, 0 < Q_inv ∧ ∀ j : Fin N, ‖q j‖⁻¹ ≤ Q_inv :=
    ⟨1 + ∑ j : Fin N, ‖q j‖⁻¹,
      one_add_sum_pos _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _),
      fun j ↦ le_of_lt (lt_one_add_sum (fun i : Fin N ↦ ‖q i‖⁻¹)
        (fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) j)⟩
  obtain ⟨K₀, hK₀, hK₀_eq⟩ : ∃ K₀ : ℝ, 0 < K₀ ∧ K₀ = R_inv / η :=
    ⟨R_inv / η, div_pos hR_inv_pos hη, rfl⟩
  obtain ⟨δ₁, hδ₁, hδ₁_1, hδ₁_2⟩ :
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / (2 * M_fwd * Q_inv) ∧ δ₁ ≤ δ / (8 * M_fwd * Q_inv) :=
    ⟨min (1 / (2 * M_fwd * Q_inv)) (δ / (8 * M_fwd * Q_inv)),
      lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨n, hn_all⟩ : ∃ n : ℕ, ∀ g ∈ F,
      hypThresh (toRealMat (w⁻¹ * g * w)) K₀ δ₁ ≤ (n : ℝ) + 1 := by
    let T_sum : ℝ := ∑ g ∈ F, hypThresh (toRealMat (w⁻¹ * g * w)) K₀ δ₁
    refine ⟨Nat.ceil T_sum, fun g hg ↦ ?_⟩
    have hle : hypThresh (toRealMat (w⁻¹ * g * w)) K₀ δ₁ ≤ T_sum :=
      Finset.single_le_sum
        (f := fun x : SpecialLinearGroup (Fin 3) ℤ ↦ hypThresh (toRealMat (w⁻¹ * x * w)) K₀ δ₁)
        (fun x _ ↦ hypThresh_nonneg _ hK₀.le hδ₁.le) hg
    linarith [Nat.le_ceil T_sum]
  let s : Fin N → SpecialLinearGroup (Fin 3) ℤ := fun j ↦ r j * h0 ^ n * w⁻¹
  refine ⟨s, fun g hg ↦ ?_⟩
  let C : Fin N → Set (SpecialLinearGroup (Fin 3) ℤ) :=
    fun j ↦ {γ | |nrm j ⬝ᵥ (toRealMat γ *ᵥ x₀)| < η * ‖toRealMat γ *ᵥ x₀‖}
  let D : Fin N → Set (SpecialLinearGroup (Fin 3) ℤ) :=
    fun j ↦ {γ | projDist (toRealMat γ *ᵥ x₀) (q j) < δ}
  let u : Fin N → SpecialLinearGroup (Fin 3) ℤ := fun j ↦ s j * g * (s j)⁻¹
  have hmap : ∀ (j : Fin N) (γ : SpecialLinearGroup (Fin 3) ℤ), γ ∉ C j → u j * γ ∈ D j := by
    intro j γ hnotC
    let x := toRealMat γ *ᵥ x₀
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (toRealMat_mulVec_ne_zero γ hx₀_ne)
    have hηx : η * ‖x‖ ≤ |nrm j ⬝ᵥ x| := not_lt.mp hnotC
    let y := toRealMat (r j)⁻¹ *ᵥ x
    have hnrm_eq : nrm j ⬝ᵥ x = v3 ⬝ᵥ y := transpose_mulVec_dot (toRealMat (r j)⁻¹) v3 x
    rw [hnrm_eq] at hηx
    have hy3 : v3 ⬝ᵥ y ≠ 0 := abs_pos.mp (lt_of_lt_of_le (mul_pos hη hx_pos) hηx)
    have hy_cone : ‖y‖ ≤ K₀ * |v3 ⬝ᵥ y| := by
      have hy_le : ‖y‖ ≤ R_inv * ‖x‖ :=
        le_trans (norm_mulVec_le_matBound _ _) (mul_le_mul_of_nonneg_right (hR_inv j) hx_pos.le)
      rw [hK₀_eq, div_mul_eq_mul_div, le_div_iff₀ hη]; nlinarith
    obtain ⟨κ, hκ, e, he_le, hhyp⟩ :=
      hyperbolic_conj_contraction (hw g hg) hK₀ hδ₁ (hn_all g hg) hy3 hy_cone
    have hact : toRealMat (u j * γ) *ᵥ x₀ = κ • (q j + toRealMat (r j) *ᵥ e) := by
      have h1 := toRealMat_conj_act (r j) w g γ n x₀
      change toRealMat (u j * γ) *ᵥ x₀ =
        toRealMat (r j) *ᵥ (toRealMat h0 ^ n *ᵥ
          (toRealMat (w⁻¹ * g * w) *ᵥ (toRealMat h0⁻¹ ^ n *ᵥ y))) at h1
      rw [h1, hhyp, Matrix.mulVec_smul, Matrix.mulVec_add]
    have hqj_ne : q j ≠ 0 := toRealMat_mulVec_ne_zero (r j) v1_ne_zero
    have hqj_ge : Q_inv⁻¹ ≤ ‖q j‖ := by
      have h := inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hqj_ne)) (hQ_inv j); rwa [inv_inv] at h
    let e' := toRealMat (r j) *ᵥ e
    have he'_norm : ‖e'‖ ≤ M_fwd * δ₁ :=
      le_trans (norm_mulVec_le_matBound _ _)
        (mul_le_mul (hM_fwd j) he_le (norm_nonneg _) hM_fwd_pos.le)
    have he'_half : ‖e'‖ ≤ ‖q j‖ / 2 := by
      have h := mul_le_mul_of_nonneg_left hδ₁_1 hM_fwd_pos.le
      have hrew : M_fwd * (1 / (2 * M_fwd * Q_inv)) = Q_inv⁻¹ / 2 := by
        field_simp [hM_fwd_pos.ne', hQ_inv_pos.ne']
      linarith
    have he'_4 : (4 / ‖q j‖) * ‖e'‖ < δ := by
      have h1 : (4 / ‖q j‖) * (M_fwd * δ₁) ≤ 4 * Q_inv * (M_fwd * δ₁) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hQ_inv j) (by norm_num)) (by positivity)
      have h := mul_le_mul_of_nonneg_left hδ₁_2 (by positivity : 0 ≤ 4 * Q_inv * M_fwd)
      have hrew : 4 * Q_inv * M_fwd * (δ / (8 * M_fwd * Q_inv)) = δ / 2 := by
        field_simp [hM_fwd_pos.ne', hQ_inv_pos.ne']; norm_num
      nlinarith [mul_le_mul_of_nonneg_left he'_norm (by positivity : 0 ≤ 4 / ‖q j‖)]
    change projDist (toRealMat (u j * γ) *ᵥ x₀) (q j) < δ
    rw [hact, projDist_smul_left hκ]
    exact lt_of_le_of_lt (projDist_add_le hqj_ne he'_half) he'_4
  exact Group.norm_average_leftRegular_le_of_bounded_overlap (M := 2) hN u C D hmap hoverlap hdisj

/-- **Powers' property for $\mathrm{SL}(3, \mathbb{Z})$**: the discrete group
$\mathrm{SL}(3, \mathbb{Z})$ satisfies `Group.HasPowersProperty`. -/
theorem hasPowersProperty_fin_three_int :
    Group.HasPowersProperty (Matrix.SpecialLinearGroup (Fin 3) ℤ) := by
  rw [Group.hasPowersProperty_iff_one_le]; intro F h1F ε hε
  let N : ℕ := Nat.ceil (((Real.sqrt 2 + 1) / ε) ^ 2) + 1
  have hN : 1 ≤ N := Nat.le_add_left 1 _
  have hN_bound : (Real.sqrt (2 : ℕ) + 1) / Real.sqrt N < ε := by
    have hlt_sq : (((Real.sqrt 2 + 1) / ε) ^ 2) < (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.le_ceil (((Real.sqrt 2 + 1) / ε) ^ 2)]
    have hsqrt_lt : (Real.sqrt 2 + 1) / ε < Real.sqrt N := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 2 + 1) / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hlt_sq
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    rw [div_lt_iff₀ hε] at hsqrt_lt; push_cast; linarith
  obtain ⟨s, hs⟩ := exists_conjugate_family_for_N F h1F N hN
  exact ⟨N, hN, s, fun g hg ↦ lt_of_le_of_lt (hs g hg) hN_bound⟩

/-! ### 6. $C^*$-Simplicity, Unique Trace, and Finite-Quotient Sharpness Contrast -/

/-- **Simplicity of $C^*_r(\mathrm{SL}(3, \mathbb{Z}))$** (Bekka--Cowling--de la Harpe): the
reduced group $C^*$-algebra of $\mathrm{SL}(3, \mathbb{Z})$ is a simple $C^*$-algebra. -/
theorem isSimpleCStarAlgebra_reducedGroupCStar_fin_three_int :
    CStarAlgebra.IsSimpleCStarAlgebra
      (PaperLib.ReducedGroupCStar (Matrix.SpecialLinearGroup (Fin 3) ℤ)) :=
  hasPowersProperty_fin_three_int.isSimpleCStarAlgebra_reducedGroupCStar

/-- **Uniqueness of trace on $C^*_r(\mathrm{SL}(3, \mathbb{Z}))$**: every continuous tracial
linear functional $\varphi : C^*_r(\mathrm{SL}(3, \mathbb{Z})) \to \mathbb{C}$ normalized by
$\varphi(1) = 1$ equals `PaperLib.canonicalGroupTrace (Matrix.SpecialLinearGroup (Fin 3) ℤ)`. -/
theorem eq_canonicalGroupTrace_reducedGroupCStar_fin_three_int
    (φ : PaperLib.ReducedGroupCStar (Matrix.SpecialLinearGroup (Fin 3) ℤ) →L[ℂ] ℂ)
    (h1 : φ 1 = 1) (htr : ∀ x y, φ (x * y) = φ (y * x)) :
    φ = PaperLib.canonicalGroupTrace (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
  hasPowersProperty_fin_three_int.eq_canonicalGroupTrace_of_tracial φ h1 htr

/-- **Uniqueness of tracial state on $C^*_r(\mathrm{SL}(3, \mathbb{Z}))$**:
`PaperLib.canonicalGroupTracePositive (Matrix.SpecialLinearGroup (Fin 3) ℤ)` is the unique tracial
state on $C^*_r(\mathrm{SL}(3, \mathbb{Z}))$. -/
theorem eq_canonicalGroupTracePositive_reducedGroupCStar_fin_three_int
    (τ : PaperLib.ReducedGroupCStar (Matrix.SpecialLinearGroup (Fin 3) ℤ) →ₚ[ℂ] ℂ)
    (hτ : τ.IsTracialState) :
    τ = PaperLib.canonicalGroupTracePositive (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
  hasPowersProperty_fin_three_int.eq_canonicalGroupTracePositive_of_isTracialState τ hτ

/-- Sharpness contrast: the finite nontrivial quotient group
$\mathrm{SL}(3, \mathbb{Z}/2\mathbb{Z})$ does not satisfy `Group.HasPowersProperty`. -/
theorem not_hasPowersProperty_fin_three_zmod_two :
    ¬ Group.HasPowersProperty (Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) := by
  have hne : transvection (by decide : (0 : Fin 3) ≠ 1) (1 : ZMod 2) ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun (congrArg Subtype.val h) 0) 1
    simp [transvection_coe] at h01
  have : Nontrivial (Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) :=
    ⟨1, transvection (by decide : (0 : Fin 3) ≠ 1) (1 : ZMod 2), hne.symm⟩
  exact Group.not_hasPowersProperty_of_finite_nontrivial

end Matrix.SpecialLinearGroup
