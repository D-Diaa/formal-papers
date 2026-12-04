module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ProperModel
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Class

/-!
# Multilinearity, Asymptotics, and Nefness for Snapper–Kleiman Intersections

Establishes:
1. Sheaf-tensor invariance `snapperSheaf_tensor_left` for `topologicalKrullDim X ≤ n` and
   multilinearity (`snapperSheaf_tensor_head`, `snapperSheaf_trivial_head`,
   `snapperSheaf_dual_head`) yielding multilinearity of `snapperIntersection` in every slot.
2. Elementary asymptotic Riemann–Roch limit `tendsto_factorial_mul_eulerCharThrough_npow_div`:
   `d! · χ_{≤ d}(X, A^{⊗ m}) / m^d → snapperIntersection k d (fun _ ↦ A)`.
3. Nefness `IsNefOver` of invertible sheaves over a field `κ`, closure under tensor product,
   powers, pullback, global generation, and compatibility with `IsVerticallyNefOver`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti.AlgebraicGeometry
open scoped Topology

namespace AlgebraicGeometry

section SnapperMultilinear

private lemma isFinitePresentation_inv_of_invertible {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFinitePresentation :=
  ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property.2

private lemma isCoherent_tensor_inv {X : Scheme.{u}} (L : InvertibleSheaf X) (F : X.Modules)
    [F.IsCoherent] : (L.obj ⊗ F).IsCoherent := by
  have _ : L.obj.IsFinitePresentation := isFinitePresentation_inv_of_invertible L
  exact inferInstance

private lemma nonempty_dual_dual_iso {X : Scheme.{u}} (L : InvertibleSheaf X) :
    Nonempty ((InvertibleSheaf.dual (InvertibleSheaf.dual L)).obj ≅ L.obj) :=
  LineBundleClass.mk_eq_mk_iff.mp (by
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv])

private lemma nonempty_dual_trivial_iso (X : Scheme.{u}) :
    Nonempty ((InvertibleSheaf.dual (InvertibleSheaf.trivial X)).obj ≅ 𝟙_ X.Modules) := by
  have hmk : LineBundleClass.mk (InvertibleSheaf.dual (InvertibleSheaf.trivial X)) =
      LineBundleClass.mk (InvertibleSheaf.trivial X) := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.mk_trivial, inv_one]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨e ≪≫ InvertibleSheaf.trivialObjIsoUnit X⟩

private lemma nonempty_dual_tensorProduct_iso {X : Scheme.{u}} (A B : InvertibleSheaf X) :
    Nonempty ((InvertibleSheaf.dual (A.tensorProduct B)).obj ≅
      B.dual.obj ⊗ A.dual.obj) := by
  have hmk : LineBundleClass.mk (InvertibleSheaf.dual (A.tensorProduct B)) =
      LineBundleClass.mk (B.dual.tensorProduct A.dual) := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      ← LineBundleClass.inv_mk, mul_inv, mul_comm]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨e ≪≫ InvertibleSheaf.tensorProductObjIso B.dual A.dual⟩

private lemma nonempty_dual_mul_npow_succ_iso {X : Scheme.{u}} (A : InvertibleSheaf X) (m : ℕ) :
    Nonempty (A.dual.obj ⊗ (A.npow (m + 1)).obj ≅ (A.npow m).obj) := by
  have hmk : LineBundleClass.mk (A.dual.tensorProduct (A.npow (m + 1))) =
      LineBundleClass.mk (A.npow m) := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_npow, pow_succ', ← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨(InvertibleSheaf.tensorProductObjIso A.dual (A.npow (m + 1))).symm ≪≫ e⟩

/-- Tensoring a coherent sheaf `F` by an invertible sheaf `L` leaves `snapperSheaf k m n F Ls`
invariant once `topologicalKrullDim X ≤ m` and `topologicalKrullDim X ≤ n`. -/
theorem snapperSheaf_tensor_left (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {m : ℕ} (hm : topologicalKrullDim X ≤ (m : WithBot ℕ∞))
    {n : ℕ} (hn : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
    (L : InvertibleSheaf X) (F : X.Modules) [F.IsCoherent]
    (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m n (L.obj ⊗ F) Ls = snapperSheaf k m n F Ls := by
  have htop : topologicalKrullDim ((⊤ : Closeds X) : Set X) < ((n + 1 : ℕ) : WithBot ℕ∞) := by
    refine lt_of_le_of_lt ((topologicalKrullDim_subspace_le X _).trans hn) ?_
    exact_mod_cast Nat.lt_succ_self n
  have hzero := snapperSheaf_eq_zero_of_isSupportedOn k hm (n := n + 1) ⊤ htop F
    (isSupportedOn_top F) (Fin.cons L.dual Ls)
  rw [snapperSheaf_succ k m n F (Fin.cons L.dual Ls)] at hzero
  have h0 : (Fin.cons L.dual Ls : Fin (n + 1) → InvertibleSheaf X) 0 = L.dual := rfl
  have hsucc : (Fin.cons L.dual Ls : Fin (n + 1) → InvertibleSheaf X) ∘ Fin.succ = Ls := by
    funext i; simp
  obtain ⟨e⟩ := nonempty_dual_dual_iso L
  rw [h0, hsucc, snapperSheaf_congr_iso k m n (whiskerRightIso e F) Ls] at hzero
  linarith

/-- `snapperSheaf` is additive in the first invertible sheaf when `topologicalKrullDim X ≤ n + 1`.
-/
theorem snapperSheaf_tensor_head (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {m : ℕ} (hm : topologicalKrullDim X ≤ (m : WithBot ℕ∞))
    {n : ℕ} (hn : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (F : X.Modules) [F.IsCoherent] (A B : InvertibleSheaf X)
    (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m (n + 1) F (Fin.cons (A.tensorProduct B) Ls) =
      snapperSheaf k m (n + 1) F (Fin.cons A Ls) +
        snapperSheaf k m (n + 1) F (Fin.cons B Ls) := by
  have _ : (A.dual.obj ⊗ F).IsCoherent := isCoherent_tensor_inv A.dual F
  have hs1 := snapperSheaf_succ k m n F (Fin.cons (A.tensorProduct B) Ls)
  have hsA := snapperSheaf_succ k m n F (Fin.cons A Ls)
  have hsB := snapperSheaf_succ k m n F (Fin.cons B Ls)
  have hsAB := snapperSheaf_succ k m n (A.dual.obj ⊗ F) (Fin.cons B Ls)
  have htl := snapperSheaf_tensor_left k hm hn A.dual F (Fin.cons B Ls)
  have hc (M : InvertibleSheaf X) :
      (Fin.cons M Ls : Fin (n + 1) → InvertibleSheaf X) 0 = M ∧
      (Fin.cons M Ls : Fin (n + 1) → InvertibleSheaf X) ∘ Fin.succ = Ls :=
    ⟨rfl, funext fun i ↦ by simp⟩
  obtain ⟨eAB⟩ := nonempty_dual_tensorProduct_iso A B
  have eF : (A.tensorProduct B).dual.obj ⊗ F ≅ B.dual.obj ⊗ (A.dual.obj ⊗ F) :=
    whiskerRightIso eAB F ≪≫ α_ B.dual.obj A.dual.obj F
  rw [(hc (A.tensorProduct B)).1, (hc (A.tensorProduct B)).2,
    snapperSheaf_congr_iso k m n eF Ls] at hs1
  rw [(hc A).1, (hc A).2] at hsA
  rw [(hc B).1, (hc B).2] at hsB hsAB
  linarith

/-- Placing the trivial invertible sheaf in the head slot makes `snapperSheaf` vanish. -/
theorem snapperSheaf_trivial_head (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (m n : ℕ) (F : X.Modules) (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m (n + 1) F (Fin.cons (InvertibleSheaf.trivial X) Ls) = 0 := by
  rw [snapperSheaf_succ k m n F (Fin.cons (InvertibleSheaf.trivial X) Ls)]
  have h0 : (Fin.cons (InvertibleSheaf.trivial X) Ls : Fin (n + 1) → InvertibleSheaf X) 0 =
      InvertibleSheaf.trivial X := rfl
  have hsucc :
      (Fin.cons (InvertibleSheaf.trivial X) Ls : Fin (n + 1) → InvertibleSheaf X) ∘ Fin.succ =
        Ls :=
    funext fun i ↦ by simp
  obtain ⟨e⟩ := nonempty_dual_trivial_iso X
  have eF : (InvertibleSheaf.trivial X).dual.obj ⊗ F ≅ F :=
    whiskerRightIso e F ≪≫ λ_ F
  rw [h0, hsucc, snapperSheaf_congr_iso k m n eF Ls, sub_self]

/-- Congruence in the invertible-sheaf tuple for `snapperSheaf` modulo `LineBundleClass`. -/
theorem snapperSheaf_congr_mk (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (m n : ℕ) (F : X.Modules)
    {Ls Ls' : Fin n → InvertibleSheaf X}
    (h : ∀ i, LineBundleClass.mk (Ls i) = LineBundleClass.mk (Ls' i)) :
    snapperSheaf k m n F Ls' = snapperSheaf k m n F Ls := by
  rw [snapperSheaf_def, snapperSheaf_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [h i]

/-- Congruence in the invertible-sheaf tuple for `snapperSheaf`. -/
theorem snapperSheaf_congr_Ls (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (m n : ℕ) (F : X.Modules)
    {Ls Ls' : Fin n → InvertibleSheaf X} (e : ∀ i, Ls i ≅ Ls' i) :
    snapperSheaf k m n F Ls' = snapperSheaf k m n F Ls :=
  snapperSheaf_congr_mk k m n F fun i ↦ LineBundleClass.mk_eq_mk_iff.mpr
    ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso (e i)⟩

/-- Dualizing the head slot negates `snapperSheaf` when `topologicalKrullDim X ≤ n + 1`. -/
theorem snapperSheaf_dual_head (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {m : ℕ} (hm : topologicalKrullDim X ≤ (m : WithBot ℕ∞))
    {n : ℕ} (hn : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (F : X.Modules) [F.IsCoherent] (A : InvertibleSheaf X)
    (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m (n + 1) F (Fin.cons A.dual Ls) =
      -snapperSheaf k m (n + 1) F (Fin.cons A Ls) := by
  have hmk : LineBundleClass.mk (A.tensorProduct A.dual) =
      LineBundleClass.mk (InvertibleSheaf.trivial X) := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv_cancel,
      LineBundleClass.mk_trivial]
  have hcongr : snapperSheaf k m (n + 1) F (Fin.cons (InvertibleSheaf.trivial X) Ls) =
      snapperSheaf k m (n + 1) F (Fin.cons (A.tensorProduct A.dual) Ls) := by
    refine snapperSheaf_congr_mk k m (n + 1) F fun j ↦ ?_
    refine Fin.cases hmk (fun _ ↦ rfl) j
  have htriv := snapperSheaf_trivial_head k m n F Ls
  have hadd := snapperSheaf_tensor_head k hm hn F A A.dual Ls
  rw [hcongr, hadd] at htriv
  linarith

private lemma update_comp_swap_eq_cons {α : Type*} {n : ℕ} (Ls : Fin (n + 1) → α)
    (i : Fin (n + 1)) (M : α) :
    Function.update Ls i M ∘ ⇑(Equiv.swap (0 : Fin (n + 1)) i) =
      Fin.cons M ((Ls ∘ ⇑(Equiv.swap (0 : Fin (n + 1)) i)) ∘ Fin.succ) := by
  funext j
  refine Fin.cases ?_ (fun r ↦ ?_) j
  · simp
  · have hne : (Equiv.swap (0 : Fin (n + 1)) i) r.succ ≠ i := by
      intro heq
      have hinj := (Equiv.swap (0 : Fin (n + 1)) i).injective
        (heq.trans (Equiv.swap_apply_left (0 : Fin (n + 1)) i).symm)
      exact Fin.succ_ne_zero r hinj
    simp [hne]

/-- `snapperIntersection` is additive under `Function.update` with `tensorProduct` once
`topologicalKrullDim X ≤ n`. -/
theorem snapperIntersection_update_tensorProduct (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {n : ℕ} (hn : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
    (Ls : Fin n → InvertibleSheaf X) (i : Fin n) (A B : InvertibleSheaf X) :
    snapperIntersection k n (Function.update Ls i (A.tensorProduct B)) =
      snapperIntersection k n (Function.update Ls i A) +
        snapperIntersection k n (Function.update Ls i B) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    have _ : (𝟙_ X.Modules).IsCoherent := inferInstance
    let σ := Equiv.swap (0 : Fin (m + 1)) i
    rw [← snapperIntersection_perm k σ (Function.update Ls i (A.tensorProduct B)),
      ← snapperIntersection_perm k σ (Function.update Ls i A),
      ← snapperIntersection_perm k σ (Function.update Ls i B),
      update_comp_swap_eq_cons, update_comp_swap_eq_cons, update_comp_swap_eq_cons,
      ← snapperSheaf_unit_eq_snapperIntersection, ← snapperSheaf_unit_eq_snapperIntersection,
      ← snapperSheaf_unit_eq_snapperIntersection]
    exact snapperSheaf_tensor_head k hn hn (𝟙_ X.Modules) A B ((Ls ∘ ⇑σ) ∘ Fin.succ)

/-- `snapperIntersection` vanishes when any slot is trivial. -/
theorem snapperIntersection_update_trivial (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (n : ℕ) (Ls : Fin n → InvertibleSheaf X) (i : Fin n) :
    snapperIntersection k n (Function.update Ls i (InvertibleSheaf.trivial X)) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let σ := Equiv.swap (0 : Fin (m + 1)) i
    rw [← snapperIntersection_perm k σ (Function.update Ls i (InvertibleSheaf.trivial X)),
      update_comp_swap_eq_cons, ← snapperSheaf_unit_eq_snapperIntersection]
    exact snapperSheaf_trivial_head k (m + 1) m (𝟙_ X.Modules) ((Ls ∘ ⇑σ) ∘ Fin.succ)

/-- Dualizing any slot negates `snapperIntersection` once `topologicalKrullDim X ≤ n`. -/
theorem snapperIntersection_update_dual (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {n : ℕ} (hn : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
    (Ls : Fin n → InvertibleSheaf X) (i : Fin n) (A : InvertibleSheaf X) :
    snapperIntersection k n (Function.update Ls i A.dual) =
      -snapperIntersection k n (Function.update Ls i A) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    have _ : (𝟙_ X.Modules).IsCoherent := inferInstance
    let σ := Equiv.swap (0 : Fin (m + 1)) i
    rw [← snapperIntersection_perm k σ (Function.update Ls i A.dual),
      ← snapperIntersection_perm k σ (Function.update Ls i A),
      update_comp_swap_eq_cons, update_comp_swap_eq_cons,
      ← snapperSheaf_unit_eq_snapperIntersection, ← snapperSheaf_unit_eq_snapperIntersection]
    exact snapperSheaf_dual_head k hn hn (𝟙_ X.Modules) A ((Ls ∘ ⇑σ) ∘ Fin.succ)

/-- Taking the `a`-th tensor power in slot `i` multiplies `snapperIntersection` by `(a : ℤ)`. -/
theorem snapperIntersection_update_npow (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {n : ℕ} (hn : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
    (Ls : Fin n → InvertibleSheaf X) (i : Fin n) (A : InvertibleSheaf X) (a : ℕ) :
    snapperIntersection k n (Function.update Ls i (A.npow a)) =
      (a : ℤ) * snapperIntersection k n (Function.update Ls i A) := by
  induction a with
  | zero =>
    rw [InvertibleSheaf.npow_zero, snapperIntersection_update_trivial, Nat.cast_zero, zero_mul]
  | succ a ih =>
    rw [InvertibleSheaf.npow_succ, snapperIntersection_update_tensorProduct k hn Ls i (A.npow a) A,
      ih, Nat.cast_succ]
    ring

/-- Scaling every coordinate `i` by `A_i^{⊗ a_i}` multiplies `snapperIntersection` by `∏ a_i`. -/
theorem snapperIntersection_npow_all (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {n : ℕ} (hn : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
    (Ls : Fin n → InvertibleSheaf X) (a : Fin n → ℕ) :
    snapperIntersection k n (fun i ↦ (Ls i).npow (a i)) =
      (∏ i : Fin n, (a i : ℤ)) * snapperIntersection k n Ls := by
  have hstep : ∀ (S : Finset (Fin n)),
      snapperIntersection k n (fun i ↦ if i ∈ S then (Ls i).npow (a i) else Ls i) =
        (∏ i ∈ S, (a i : ℤ)) * snapperIntersection k n Ls := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      let Ms : Fin n → InvertibleSheaf X := fun j ↦ if j ∈ S then (Ls j).npow (a j) else Ls j
      have heq : (fun j ↦ if j ∈ insert i S then (Ls j).npow (a j) else Ls j) =
          Function.update Ms i ((Ls i).npow (a i)) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Ms]
      have hupd : Function.update Ms i (Ls i) = Ms := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [Ms, hi]
        · simp [hj, Ms]
      rw [heq, snapperIntersection_update_npow k hn Ms i (Ls i) (a i), hupd, ih,
        Finset.prod_insert hi, mul_assoc]
  simpa using hstep Finset.univ

end SnapperMultilinear

section Asymptotics

private lemma sum_pow_bounds (r m : ℕ) :
    ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, (j : ℝ) ^ r ≤ (m : ℝ) ^ (r + 1) ∧
    (m : ℝ) ^ (r + 1) ≤ ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r := by
  have hstep : ∀ j : ℕ,
      ((r : ℝ) + 1) * (j : ℝ) ^ r ≤ ((j : ℝ) + 1) ^ (r + 1) - (j : ℝ) ^ (r + 1) ∧
      ((j : ℝ) + 1) ^ (r + 1) - (j : ℝ) ^ (r + 1) ≤ ((r : ℝ) + 1) * ((j : ℝ) + 1) ^ r := by
    intro j
    have hdiff : ((j : ℝ) + 1) ^ (r + 1) - (j : ℝ) ^ (r + 1) =
        ∑ k ∈ Finset.range (r + 1), ((j : ℝ) + 1) ^ k * (j : ℝ) ^ (r - k) := by
      have h := geom_sum₂_mul ((j : ℝ) + 1) (j : ℝ) (r + 1)
      have h1 : (j : ℝ) + 1 - (j : ℝ) = 1 := by ring
      rw [h1, mul_one] at h
      simpa [Nat.succ_sub_succ_eq_sub] using h.symm
    have hlo : ∑ k ∈ Finset.range (r + 1), (j : ℝ) ^ r ≤
        ∑ k ∈ Finset.range (r + 1), ((j : ℝ) + 1) ^ k * (j : ℝ) ^ (r - k) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : (j : ℝ) ^ k * (j : ℝ) ^ (r - k) = (j : ℝ) ^ r := by
        rw [← pow_add, Nat.add_sub_of_le hkr]
      rw [← hpow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg j) (by linarith) k)
        (pow_nonneg (Nat.cast_nonneg j) _)
    have hhi : ∑ k ∈ Finset.range (r + 1), ((j : ℝ) + 1) ^ k * (j : ℝ) ^ (r - k) ≤
        ∑ k ∈ Finset.range (r + 1), ((j : ℝ) + 1) ^ r := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : ((j : ℝ) + 1) ^ k * ((j : ℝ) + 1) ^ (r - k) = ((j : ℝ) + 1) ^ r := by
        rw [← pow_add, Nat.add_sub_of_le hkr]
      rw [← hpow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg j) (by linarith) (r - k))
        (pow_nonneg (by positivity) k)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      at hlo hhi
    rw [← hdiff] at hlo hhi
    exact ⟨hlo, hhi⟩
  have htel : ∑ j ∈ Finset.range m, (((j : ℝ) + 1) ^ (r + 1) - (j : ℝ) ^ (r + 1)) =
      (m : ℝ) ^ (r + 1) := by
    have hs := Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (r + 1)) m
    simp only [Nat.cast_add, Nat.cast_one] at hs
    rw [hs, Nat.cast_zero, zero_pow (Nat.succ_ne_zero r), sub_zero]
  constructor
  · calc ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, (j : ℝ) ^ r
        = ∑ j ∈ Finset.range m, ((r : ℝ) + 1) * (j : ℝ) ^ r := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range m, (((j : ℝ) + 1) ^ (r + 1) - (j : ℝ) ^ (r + 1)) :=
          Finset.sum_le_sum fun j _ ↦ (hstep j).1
      _ = (m : ℝ) ^ (r + 1) := htel
  · calc (m : ℝ) ^ (r + 1)
        = ∑ j ∈ Finset.range m, (((j : ℝ) + 1) ^ (r + 1) - (j : ℝ) ^ (r + 1)) := htel.symm
      _ ≤ ∑ j ∈ Finset.range m, ((r : ℝ) + 1) * ((j : ℝ) + 1) ^ r :=
          Finset.sum_le_sum fun j _ ↦ (hstep j).2
      _ = ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r := (Finset.mul_sum _ _ _).symm

private lemma tendsto_sum_succ_pow_div (r : ℕ) :
    Tendsto (fun m : ℕ ↦ (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) /
        (m : ℝ) ^ (r + 1))
      atTop (𝓝 1) := by
  have hdiff : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r - ∑ j ∈ Finset.range m, (j : ℝ) ^ r ≤
        (m : ℝ) ^ r := by
    intro m
    rw [← Finset.sum_sub_distrib]
    have hs := Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ r) m
    simp only [Nat.cast_add, Nat.cast_one] at hs
    rw [hs]
    exact sub_le_self _ (by positivity)
  have hlo : ∀ᶠ m : ℕ in atTop,
      (1 : ℝ) ≤ (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) / (m : ℝ) ^ (r + 1) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (r + 1) := by positivity
    rw [le_div_iff₀ hm_pos, one_mul]
    exact (sum_pow_bounds r m).2
  have hhi : ∀ᶠ m : ℕ in atTop,
      (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) / (m : ℝ) ^ (r + 1) ≤
        1 + ((r : ℝ) + 1) / (m : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (r + 1) := by positivity
    have hsum_le : ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r ≤
        ∑ j ∈ Finset.range m, (j : ℝ) ^ r + (m : ℝ) ^ r := by linarith [hdiff m]
    have hle : ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r ≤
        (m : ℝ) ^ (r + 1) + ((r : ℝ) + 1) * (m : ℝ) ^ r := by
      calc ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r
          ≤ ((r : ℝ) + 1) * (∑ j ∈ Finset.range m, (j : ℝ) ^ r + (m : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, (j : ℝ) ^ r + ((r : ℝ) + 1) * (m : ℝ) ^ r :=
              mul_add _ _ _
        _ ≤ (m : ℝ) ^ (r + 1) + ((r : ℝ) + 1) * (m : ℝ) ^ r :=
              add_le_add (sum_pow_bounds r m).1 le_rfl
    have hdiv : ((m : ℝ) ^ (r + 1) + ((r : ℝ) + 1) * (m : ℝ) ^ r) / (m : ℝ) ^ (r + 1) =
        1 + ((r : ℝ) + 1) / (m : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      rw [add_div, div_self hpow_pos.ne', pow_succ]
      field_simp [hm_ne]
    exact (div_le_div_iff_of_pos_right hpow_pos).mpr hle |>.trans_eq hdiv
  have hlim_hi : Tendsto (fun m : ℕ ↦ 1 + ((r : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (r : ℝ) + 1)).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

private lemma tendsto_cesaro_pow {u v : ℕ → ℝ} {r : ℕ} {L : ℝ}
    (hv : ∀ m : ℕ, v m = v 0 + ∑ j ∈ Finset.range m, u (j + 1))
    (hu : Tendsto (fun j : ℕ ↦ ((r.factorial : ℝ) * u (j + 1)) / ((j : ℝ) + 1) ^ r)
      atTop (𝓝 L)) :
    Tendsto (fun m : ℕ ↦ (((r + 1).factorial : ℝ) * v m) / (m : ℝ) ^ (r + 1))
      atTop (𝓝 L) := by
  let err : ℕ → ℝ := fun j ↦ ((r.factorial : ℝ) * u (j + 1)) / ((j : ℝ) + 1) ^ r - L
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using hu.sub (tendsto_const_nhds (x := L))
  have herr_abs : Tendsto (fun j ↦ |err j|) atTop (𝓝 0) := by
    simpa using herr.abs
  have hu_eq : ∀ j : ℕ, ((r.factorial : ℝ) * u (j + 1)) =
      L * ((j : ℝ) + 1) ^ r + ((j : ℝ) + 1) ^ r * err j := by
    intro j
    have hj : ((j : ℝ) + 1) ^ r ≠ 0 := by positivity
    dsimp only [err]
    field_simp [hj]
    ring
  have hv_eq : ∀ m : ℕ, ((r + 1).factorial : ℝ) * v m =
      ((r + 1).factorial : ℝ) * v 0 +
      L * (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) +
      ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * err j := by
    intro m
    have hfac : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hv m, mul_add, Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.range m, ((r + 1).factorial : ℝ) * u (j + 1) =
        L * (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) +
        ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * err j := by
      calc ∑ j ∈ Finset.range m, ((r + 1).factorial : ℝ) * u (j + 1)
          = ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, (r.factorial : ℝ) * u (j + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hfac, mul_assoc]
        _ = ((r : ℝ) + 1) * ∑ j ∈ Finset.range m,
              (L * ((j : ℝ) + 1) ^ r + ((j : ℝ) + 1) ^ r * err j) := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ hu_eq j
        _ = L * (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) +
            ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * err j := by
              rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
              ring
    rw [hsum, add_assoc]
  have hterm0 : Tendsto (fun m : ℕ ↦ (((r + 1).factorial : ℝ) * v 0) / (m : ℝ) ^ (r + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero r) |>.comp
      tendsto_natCast_atTop_atTop)
  have hterm1 : Tendsto (fun m : ℕ ↦
      (L * (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r)) / (m : ℝ) ^ (r + 1))
      atTop (𝓝 L) := by
    simpa [mul_div_assoc, mul_one] using tendsto_const_nhds.mul (tendsto_sum_succ_pow_div r)
  have hterm2 : Tendsto (fun m : ℕ ↦
      (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * err j) / (m : ℝ) ^ (r + 1))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp herr_abs (ε / 4) (by positivity)
    let C : ℝ := ((r : ℝ) + 1) * ∑ j ∈ Finset.range M, ((j : ℝ) + 1) ^ r * |err j|
    have hpow_lim : Tendsto (fun m : ℕ ↦ C / (m : ℝ) ^ (r + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (Nat.succ_ne_zero r)).comp tendsto_natCast_atTop_atTop)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hpow_lim (ε / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_sum_succ_pow_div r) 1 zero_lt_one
    refine ⟨max M (max N₁ N₂), fun m hm ↦ ?_⟩
    have hmM : M ≤ m := le_trans (le_max_left _ _) hm
    have hmN1 : N₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hmN2 : N₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (r + 1) := by
      have hm1 : 1 ≤ m := by
        by_contra hlt
        have hm0 : m = 0 := by omega
        have hN2_d := hN₂ m hmN2
        rw [hm0, Nat.cast_zero, zero_pow (Nat.succ_ne_zero r), div_zero, Real.dist_eq,
          zero_sub, abs_neg, abs_one] at hN2_d
        exact lt_irrefl (1 : ℝ) hN2_d
      positivity
    have hsum_split : ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * |err j| =
        ∑ j ∈ Finset.range M, ((j : ℝ) + 1) ^ r * |err j| +
        ∑ j ∈ Finset.Ico M m, ((j : ℝ) + 1) ^ r * |err j| :=
      (Finset.sum_range_add_sum_Ico (fun j ↦ ((j : ℝ) + 1) ^ r * |err j|) hmM).symm
    have htail : ∑ j ∈ Finset.Ico M m, ((j : ℝ) + 1) ^ r * |err j| ≤
        (ε / 4) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r := by
      calc ∑ j ∈ Finset.Ico M m, ((j : ℝ) + 1) ^ r * |err j|
          ≤ ∑ j ∈ Finset.Ico M m, ((j : ℝ) + 1) ^ r * (ε / 4) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjM : M ≤ j := (Finset.mem_Ico.mp hj).1
              have hj_dist := hM j hjM
              rw [Real.dist_eq, sub_zero, abs_abs] at hj_dist
              exact mul_le_mul_of_nonneg_left hj_dist.le (by positivity)
        _ = (ε / 4) * ∑ j ∈ Finset.Ico M m, ((j : ℝ) + 1) ^ r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ ≤ (ε / 4) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                (fun j _ _ ↦ by positivity)) (by positivity)
    have hratio : (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) / (m : ℝ) ^ (r + 1) ≤
        2 := by
      have hd := hN₂ m hmN2
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    have hhead : C / (m : ℝ) ^ (r + 1) ≤ ε / 4 := by
      have hd := hN₁ m hmN1
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans hd.le
    have hnum_le : ((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * |err j| ≤
        C + (ε / 4) * (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) := by
      rw [hsum_split, mul_add]
      dsimp only [C]
      refine add_le_add le_rfl ?_
      calc ((r : ℝ) + 1) * ∑ j ∈ Finset.Ico M m, ((j : ℝ) + 1) ^ r * |err j|
          ≤ ((r : ℝ) + 1) * ((ε / 4) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) :=
              mul_le_mul_of_nonneg_left htail (by positivity)
        _ = (ε / 4) * (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) := by ring
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hm_pos]
    calc |((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * err j| / (m : ℝ) ^ (r + 1)
        ≤ (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * |err j|) /
            (m : ℝ) ^ (r + 1) := by
          gcongr
          rw [abs_mul, abs_of_nonneg (by positivity)]
          gcongr
          calc |∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * err j|
              ≤ ∑ j ∈ Finset.range m, |((j : ℝ) + 1) ^ r * err j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * |err j| := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (C + (ε / 4) * (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r)) /
            (m : ℝ) ^ (r + 1) := div_le_div_of_nonneg_right hnum_le hm_pos.le
      _ = C / (m : ℝ) ^ (r + 1) + (ε / 4) *
            ((((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r) / (m : ℝ) ^ (r + 1)) := by
          ring
      _ ≤ ε / 4 + (ε / 4) * 2 :=
          add_le_add hhead (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ < ε := by linarith
  have hfull : Tendsto (fun m : ℕ ↦
      (((r + 1).factorial : ℝ) * v 0) / (m : ℝ) ^ (r + 1) +
      (L * (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r)) / (m : ℝ) ^ (r + 1) +
      (((r : ℝ) + 1) * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ r * err j) / (m : ℝ) ^ (r + 1))
      atTop (𝓝 (0 + L + 0)) := (hterm0.add hterm1).add hterm2
  simp only [zero_add, add_zero] at hfull
  refine hfull.congr fun m ↦ ?_
  rw [hv_eq m, add_div, add_div]

/-- Asymptotic Riemann–Roch limit for `snapperIntersection` via iterated difference recursion on
`snapperSheaf`: `d! · χ_{≤ d}(X, A^{⊗ m}) / m^d → (A^d)`. -/
theorem tendsto_factorial_mul_eulerCharThrough_npow_div (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {d : ℕ} (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (A : InvertibleSheaf X) :
    Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) *
        (LineBundleClass.eulerCharThrough k d (LineBundleClass.mk A ^ m) : ℝ)) / (m : ℝ) ^ d)
      atTop (𝓝 (snapperIntersection k d (fun _ ↦ A) : ℝ)) := by
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : (𝟙_ X.Modules).IsCoherent := inferInstance
  let φ : ℕ → ℕ → ℤ := fun n m ↦ snapperSheaf k d n ((A.npow m).obj ⊗ 𝟙_ X.Modules) (fun _ ↦ A)
  have htop_eq : ∀ m : ℕ, φ d m = snapperIntersection k d (fun _ ↦ A) := fun m ↦ by
    dsimp only [φ]
    rw [snapperSheaf_tensor_left k hd hd (A.npow m) (𝟙_ X.Modules) (fun _ ↦ A),
      snapperSheaf_unit_eq_snapperIntersection]
  have hstep : ∀ n m : ℕ, φ (n + 1) (m + 1) = φ n (m + 1) - φ n m := by
    intro n m
    dsimp only [φ]
    rw [snapperSheaf_succ k d n ((A.npow (m + 1)).obj ⊗ 𝟙_ X.Modules) (fun _ ↦ A)]
    obtain ⟨e⟩ := nonempty_dual_mul_npow_succ_iso A m
    have eF : A.dual.obj ⊗ ((A.npow (m + 1)).obj ⊗ 𝟙_ X.Modules) ≅
        (A.npow m).obj ⊗ 𝟙_ X.Modules :=
      (α_ _ _ _).symm ≪≫ whiskerRightIso e (𝟙_ X.Modules)
    rw [snapperSheaf_congr_iso k d n eF]
    rfl
  have hsum : ∀ n m : ℕ,
      (φ n m : ℝ) = (φ n 0 : ℝ) + ∑ j ∈ Finset.range m, (φ (n + 1) (j + 1) : ℝ) := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      have hs := congrArg (Int.cast (R := ℝ)) (hstep n m)
      push_cast at hs
      linarith
  have hdesc : ∀ r : ℕ, r ≤ d →
      Tendsto (fun m : ℕ ↦ ((r.factorial : ℝ) * (φ (d - r) m : ℝ)) / (m : ℝ) ^ r)
        atTop (𝓝 (snapperIntersection k d (fun _ ↦ A) : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, div_one,
        htop_eq]
      exact tendsto_const_nhds
    | succ r ih =>
      intro hr
      have hdr : d - (r + 1) + 1 = d - r := by omega
      have ih' := ih (Nat.le_of_succ_le hr)
      have ih_shift : Tendsto (fun j : ℕ ↦
          ((r.factorial : ℝ) * (φ (d - (r + 1) + 1) (j + 1) : ℝ)) / ((j : ℝ) + 1) ^ r)
          atTop (𝓝 (snapperIntersection k d (fun _ ↦ A) : ℝ)) := by
        rw [hdr]
        refine (ih'.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ ?_
        simp [Nat.cast_add, Nat.cast_one]
      exact @tendsto_cesaro_pow (fun m ↦ (φ (d - (r + 1) + 1) m : ℝ))
        (fun m ↦ (φ (d - (r + 1)) m : ℝ)) r (snapperIntersection k d (fun _ ↦ A) : ℝ)
        (hsum (d - (r + 1))) ih_shift
  have h0 := hdesc d le_rfl
  rw [Nat.sub_self] at h0
  refine h0.congr fun m ↦ ?_
  congr 2
  have hφ0 : φ 0 m = LineBundleClass.eulerCharThrough k d (LineBundleClass.mk A ^ m) := by
    dsimp only [φ]
    rw [snapperSheaf_def]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp [Finset.eq_empty_of_isEmpty]
    rw [huniv, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.prod_empty]
    have e : 𝟙_ X.Modules ⊗ ((A.npow m).obj ⊗ 𝟙_ X.Modules) ≅ (A.npow m).obj :=
      λ_ _ ≪≫ ρ_ _
    have h1 : (1 : LineBundleClass X) = LineBundleClass.mk (InvertibleSheaf.trivial X) :=
      LineBundleClass.mk_trivial.symm
    rw [h1, eulerCharTensorClass_mk,
      ← InvertibleSheaf.mk_npow A m, LineBundleClass.eulerCharThrough_mk]
    exact Scheme.Modules.eulerCharBelow_congr k
      (whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) _ ≪≫ e) (d + 1)
  rw [hφ0]

end Asymptotics

section NefOver

/-- An invertible sheaf `L` on a `κ`-scheme `W` is **nef over `κ`** if `(L · C) ≥ 0` on every
regular proper integral `κ`-curve `C ⟶ W` over `κ`. -/
def IsNefOver (κ : Type u) [Field κ] {W : Scheme.{u}} [W.Over (Spec (.of κ))]
    (L : InvertibleSheaf W) : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of κ))]
    [C.IsProperVarietyOver κ] [IsRegular C],
    C.varietyDim κ = 1 →
    ∀ (f : C ⟶ W) [f.IsOver (Spec (.of κ))],
      0 ≤ LineBundleClass.intersectionNumber κ f (LineBundleClass.mk L)

/-- Definitional characterization of `IsNefOver`. -/
theorem isNefOver_def (κ : Type u) [Field κ] {W : Scheme.{u}} [W.Over (Spec (.of κ))]
    (L : InvertibleSheaf W) :
    IsNefOver κ L ↔
      ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of κ))]
        [C.IsProperVarietyOver κ] [IsRegular C],
        C.varietyDim κ = 1 →
        ∀ (f : C ⟶ W) [f.IsOver (Spec (.of κ))],
          0 ≤ LineBundleClass.intersectionNumber κ f (LineBundleClass.mk L) := Iff.rfl

/-- Nefness over `κ` is invariant under isomorphism of invertible sheaves. -/
theorem IsNefOver.of_iso {κ : Type u} [Field κ] {W : Scheme.{u}} [W.Over (Spec (.of κ))]
    {L₁ L₂ : InvertibleSheaf W} (h : IsNefOver κ L₁) (e : L₁ ≅ L₂) : IsNefOver κ L₂ := by
  intro C _ _ _ _ hdim f _
  have hmk : LineBundleClass.mk L₁ = LineBundleClass.mk L₂ :=
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W).ι.mapIso e⟩
  rw [← hmk]
  exact h C hdim f

/-- The trivial invertible sheaf is nef over `κ`. -/
theorem isNefOver_trivial (κ : Type u) [Field κ] (W : Scheme.{u}) [W.Over (Spec (.of κ))] :
    IsNefOver κ (InvertibleSheaf.trivial W) := by
  intro C _ _ _ _ _ f _
  rw [LineBundleClass.mk_trivial, LineBundleClass.intersectionNumber_one]

/-- Pullback along a `κ`-morphism preserves `IsNefOver`. -/
theorem IsNefOver.pullback {κ : Type u} [Field κ] {W₁ W₂ : Scheme.{u}}
    [Scheme.Over W₁ (Spec (.of κ))] [Scheme.Over W₂ (Spec (.of κ))]
    (g : W₁ ⟶ W₂) [g.IsOver (Spec (.of κ))]
    {L : InvertibleSheaf W₂} (hL : IsNefOver κ L) :
    IsNefOver κ ((InvertibleSheaf.pullback g).obj L) := by
  intro C _ _ _ _ hdim f _
  rw [← LineBundleClass.pullback_mk, LineBundleClass.intersectionNumber_pullback]
  exact hL C hdim (f ≫ g)

private lemma curve_regular_cohom_nef {κ : Type u} [Field κ] (C : Scheme.{u}) [IsIntegral C]
    [C.Over (Spec (.of κ))] [C.IsProperVarietyOver κ] [IsRegular C]
    (hdim : C.varietyDim κ = 1) :
    (∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))) ∧
    RelativeDimensionLE 1 (C ↘ Spec (.of κ)) ∧
    FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  have hkrull : topologicalKrullDim C = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hdim]; rfl
  have hdvr : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    fun _ ↦ inferInstance
  have hrel : RelativeDimensionLE 1 (C ↘ Spec (.of κ)) :=
    (relativeDimensionLE_iff_of_field (C ↘ Spec (.of κ))).mpr hkrull.le
  have hfd : FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    finiteDimensional_cohomology_one_trivial_of_isProper κ hkrull
  exact ⟨hdvr, hrel, hfd⟩

/-- Tensor product of nef invertible sheaves is nef. -/
theorem IsNefOver.tensorProduct {κ : Type u} [Field κ] {W : Scheme.{u}} [W.Over (Spec (.of κ))]
    {L₁ L₂ : InvertibleSheaf W} (h₁ : IsNefOver κ L₁) (h₂ : IsNefOver κ L₂) :
    IsNefOver κ (L₁.tensorProduct L₂) := by
  intro C _ _ _ _ hdim f _
  obtain ⟨_, _, _⟩ := curve_regular_cohom_nef C hdim
  rw [LineBundleClass.mk_tensorProduct, LineBundleClass.intersectionNumber_mul]
  exact add_nonneg (h₁ C hdim f) (h₂ C hdim f)

/-- Every `ℕ`-tensor power of a nef invertible sheaf is nef. -/
theorem IsNefOver.npow {κ : Type u} [Field κ] {W : Scheme.{u}} [W.Over (Spec (.of κ))]
    {L : InvertibleSheaf W} (h : IsNefOver κ L) (n : ℕ) : IsNefOver κ (L.npow n) := by
  induction n with
  | zero => exact isNefOver_trivial κ W
  | succ n ih => exact IsNefOver.tensorProduct ih h

/-- If `L^{⊗ n}` (`n > 0`) is nef, then `L` is nef. -/
theorem IsNefOver.of_npow {κ : Type u} [Field κ] {W : Scheme.{u}} [W.Over (Spec (.of κ))]
    {L : InvertibleSheaf W} {n : ℕ} (hn : 0 < n) (h : IsNefOver κ (L.npow n)) :
    IsNefOver κ L := by
  intro C _ _ _ _ hdim f _
  obtain ⟨_, _, _⟩ := curve_regular_cohom_nef C hdim
  have hpow := h C hdim f
  rw [InvertibleSheaf.mk_npow, LineBundleClass.intersectionNumber_pow] at hpow
  exact nonneg_of_mul_nonneg_right hpow (Int.natCast_pos.mpr hn)

/-- Every globally generated invertible sheaf is nef over `κ`. -/
theorem isNefOver_of_isGloballyGenerated (κ : Type u) [Field κ] {W : Scheme.{u}}
    [W.Over (Spec (.of κ))] {L : InvertibleSheaf W} (hL : L.IsGloballyGenerated) :
    IsNefOver κ L := by
  intro C _ _ _ _ hdim f _
  have hkrull : topologicalKrullDim C = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hdim]; rfl
  have _ : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of κ))
  have _ : (InvertibleSheaf.trivial C).obj.IsFinitePresentation :=
    isFinitePresentation_inv_of_invertible (InvertibleSheaf.trivial C)
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of κ)) :=
    (relativeDimensionLE_iff_of_field (C ↘ Spec (.of κ))).mpr hkrull.le
  have _ : FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    finiteDimensional_cohomology_of_isProper κ _ 0
  have _ : FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    finiteDimensional_cohomology_one_trivial_of_isProper κ hkrull
  let c : C := genericPoint C
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hL (f c)
  let L' := (InvertibleSheaf.pullback f).obj L
  let t : Γ(L'.obj, ⊤) := f.pullbackSections L.obj ⊤ s
  have ht_eq : L'.obj.nonvanishingLocus t = f ⁻¹ᵁ L.obj.nonvanishingLocus s :=
    InvertibleSheaf.nonvanishingLocus_pullbackSections f L ⊤ s
  have ht_mem : c ∈ L'.obj.nonvanishingLocus t := by
    rw [ht_eq]; exact hs
  have ht_ne : t ≠ 0 := by
    intro h0
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at ht_mem
    exact ht_mem
  rw [LineBundleClass.intersectionNumber_mk]
  exact L'.eulerDegree_nonneg_of_ne_zero κ t ht_ne

/-- Restriction of a vertically nef model line bundle `ℒ` on `𝒳` to a special-fiber scheme `V`
over `κ(K°)` is nef over `κ(K°)`. -/
theorem IsVerticallyNefOver.isNefOver_pullback {K : Type u} [NormedField K] [IsUltrametricDist K]
    {𝒳 V : Scheme.{u}} [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [V.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    (ι : V ⟶ 𝒳)
    (hι : ι ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue (NormedField.valuationSubring K))))
    {ℒ : InvertibleSheaf 𝒳} (hℒ : IsVerticallyNefOver K 𝒳 ℒ) :
    IsNefOver (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      ((InvertibleSheaf.pullback ι).obj ℒ) := by
  intro C _ _ _ _ hdim f _
  rw [← LineBundleClass.pullback_mk, LineBundleClass.intersectionNumber_pullback]
  refine (isVerticallyNefOver_iff K ℒ).mp hℒ C hdim (f ≫ ι) ?_
  rw [Category.assoc, hι, ← Category.assoc,
    HomIsOver.comp_over (f := f)
      (S := Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]

end NefOver

end AlgebraicGeometry
