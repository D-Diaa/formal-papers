/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticStruct

import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry
import PaperLib.ModelTheory.OMinimality.Closure.Selector

/-!
# First-Order Definability Combinators and Skolem Choice for `Real.OMinimalStructure`

Provides ergonomic `Fin.snoc`-based definability combinators and definable Skolem choice for any
`Real.OMinimalStructure` on `ℝ`:

1. Predicate and function combinators (`isDef_exists`, `isDef_forall`, `isDef_exists_unique`,
   `isDef_fun_lt`, `isDef_fun_le`, `isDef_fun_eq`, `isDef_preimage_map`, `isDef_map_snoc`,
   `isDef_fiber_const`, etc.).
2. Unary and multi-coordinate definable Skolem choice
   (`Real.OMinimalStructure.exists_definableFun_skolem`,
   `Real.OMinimalStructure.exists_definableMap_skolem`).
3. Basic 1-dimensional consequences (`Real.OMinimalStructure.exists_Ioo_subset_of_infinite`,
   `Real.OMinimalStructure.exists_subinterval_continuousOn`).
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language Set Topology

namespace Real

/-! ### 1. First-Order Definability Combinators -/

theorem OMinimalStructure.isDef_exists {D : OMinimalStructure} {n : ℕ}
    {P : (Fin n → ℝ) → ℝ → Prop}
    (hP : D.IsDefinable {w : Fin (n + 1) → ℝ | P (Fin.init w) (w (Fin.last n))}) :
    D.IsDefinable {x : Fin n → ℝ | ∃ y : ℝ, P x y} :=
  hP.exists_snoc.of_eq (by ext x; simp)

theorem OMinimalStructure.isDef_forall {D : OMinimalStructure} {n : ℕ}
    {P : (Fin n → ℝ) → ℝ → Prop}
    (hP : D.IsDefinable {w : Fin (n + 1) → ℝ | P (Fin.init w) (w (Fin.last n))}) :
    D.IsDefinable {x : Fin n → ℝ | ∀ y : ℝ, P x y} :=
  hP.compl.exists_snoc.compl.of_eq (by ext x; simp)

theorem OMinimalStructure.isDef_and {D : OMinimalStructure} {n : ℕ} {P Q : (Fin n → ℝ) → Prop}
    (hP : D.IsDefinable {x | P x}) (hQ : D.IsDefinable {x | Q x}) :
    D.IsDefinable {x | P x ∧ Q x} := hP.inter hQ

theorem OMinimalStructure.isDef_or {D : OMinimalStructure} {n : ℕ} {P Q : (Fin n → ℝ) → Prop}
    (hP : D.IsDefinable {x | P x}) (hQ : D.IsDefinable {x | Q x}) :
    D.IsDefinable {x | P x ∨ Q x} := hP.union hQ

theorem OMinimalStructure.isDef_not {D : OMinimalStructure} {n : ℕ} {P : (Fin n → ℝ) → Prop}
    (hP : D.IsDefinable {x | P x}) :
    D.IsDefinable {x | ¬ P x} := hP.compl

theorem OMinimalStructure.isDef_imp {D : OMinimalStructure} {n : ℕ} {P Q : (Fin n → ℝ) → Prop}
    (hP : D.IsDefinable {x | P x}) (hQ : D.IsDefinable {x | Q x}) :
    D.IsDefinable {x | P x → Q x} :=
  (hP.compl.union hQ).of_eq (by ext x; simp [imp_iff_not_or])

theorem OMinimalStructure.isDef_iInter_fin {D : OMinimalStructure} {k n : ℕ}
    {F : Fin k → Set (Fin n → ℝ)} (hF : ∀ i : Fin k, D.IsDefinable (F i)) :
    D.IsDefinable (⋂ i : Fin k, F i) := by
  induction k with
  | zero => exact (OMinimalStructure.IsDefinable.univ D n).of_eq (by ext x; simp)
  | succ k ih =>
    exact ((hF 0).inter (ih fun i ↦ hF i.succ)).of_eq (by
      ext x
      simpa only [mem_inter_iff, mem_iInter] using (@Fin.forall_fin_succ k (x ∈ F ·)).symm)

theorem OMinimalStructure.isDef_iUnion_fin {D : OMinimalStructure} {k n : ℕ}
    {F : Fin k → Set (Fin n → ℝ)} (hF : ∀ i : Fin k, D.IsDefinable (F i)) :
    D.IsDefinable (⋃ i : Fin k, F i) :=
  (OMinimalStructure.isDef_iInter_fin fun i ↦ (hF i).compl).compl.of_eq (by ext x; simp)

theorem OMinimalStructure.isDef_preimage_fun_tuple {D : OMinimalStructure} {n k : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) {f : Fin k → (Fin n → ℝ) → ℝ}
    (hf : ∀ j, D.IsDefinableFun U (f j)) {B : Set (Fin k → ℝ)} (hB : D.IsDefinable B) :
    D.IsDefinable {x : Fin n → ℝ | x ∈ U ∧ (fun j ↦ f j x) ∈ B} := by
  have hB' : D.IsDefinable {z : Fin (n + k) → ℝ | (fun j : Fin k ↦ z (Fin.natAdd n j)) ∈ B} :=
    hB.preimage_coord (Fin.natAdd n)
  have hU' : D.IsDefinable {z : Fin (n + k) → ℝ | (fun i : Fin n ↦ z (Fin.castAdd k i)) ∈ U} :=
    hU.preimage_coord (Fin.castAdd k)
  have hG : ∀ j : Fin k, D.IsDefinable
      {z : Fin (n + k) → ℝ |
        (fun i : Fin n ↦ z (Fin.castAdd k i)) ∈ U ∧
        z (Fin.natAdd n j) = f j (fun i : Fin n ↦ z (Fin.castAdd k i))} := fun j ↦ by
    let σ : Fin (n + 1) → Fin (n + k) := Fin.lastCases (Fin.natAdd n j) (Fin.castAdd k)
    refine ((hf j).preimage_coord σ).of_eq (Set.ext fun z ↦ ?_)
    have hinit : Fin.init (z ∘ σ) = fun i : Fin n ↦ z (Fin.castAdd k i) :=
      funext fun i ↦ by simp [Fin.init, σ]
    have hlast : (z ∘ σ) (Fin.last n) = z (Fin.natAdd n j) := by simp [σ]
    simp only [mem_ofPred_eq, hinit, hlast]
  refine (((hU'.inter hB').inter (OMinimalStructure.isDef_iInter_fin hG)).exists_append).of_eq
    (Set.ext fun x ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨y, ⟨hxU, hyB⟩, hyG⟩
    have hxf : ∀ j, y j = f j x := fun j ↦ by
      have hj := (hyG j).2
      simpa only [Fin.append_left, Fin.append_right] using hj
    refine ⟨by simpa only [Fin.append_left] using hxU, ?_⟩
    have hy_eq : (fun j ↦ f j x) = y := funext fun j ↦ (hxf j).symm
    rw [hy_eq]
    simpa only [Fin.append_right] using hyB
  · rintro ⟨hxU, hxB⟩
    refine ⟨fun j ↦ f j x, ⟨by simpa only [Fin.append_left] using hxU,
      by simpa only [Fin.append_right] using hxB⟩, fun j ↦ ?_⟩
    exact ⟨by simpa only [Fin.append_left] using hxU,
      by simp only [Fin.append_left, Fin.append_right]⟩

theorem OMinimalStructure.isDef_preimage_map {D : OMinimalStructure} {n k : ℕ}
    {g : (Fin n → ℝ) → (Fin k → ℝ)} (hg : D.IsDefinableMap Set.univ g)
    {B : Set (Fin k → ℝ)} (hB : D.IsDefinable B) :
    D.IsDefinable {x : Fin n → ℝ | g x ∈ B} :=
  (OMinimalStructure.isDef_preimage_fun_tuple (OMinimalStructure.IsDefinable.univ D n)
    (OMinimalStructure.isDefinableMap_iff.mp hg).2 hB).of_eq (by ext x; simp)

theorem OMinimalStructure.isDef_map_id (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinableMap Set.univ (id : (Fin n → ℝ) → Fin n → ℝ) :=
  OMinimalStructure.isDefinableMap_iff.mpr
    ⟨OMinimalStructure.IsDefinable.univ D n,
     fun i ↦ OMinimalStructure.IsDefinableFun.proj (OMinimalStructure.IsDefinable.univ D n) i⟩

theorem OMinimalStructure.isDef_map_init (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinableMap Set.univ (Fin.init : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
  OMinimalStructure.isDefinableMap_iff.mpr
    ⟨OMinimalStructure.IsDefinable.univ D (n + 1),
     fun i ↦ OMinimalStructure.IsDefinableFun.proj
       (OMinimalStructure.IsDefinable.univ D (n + 1)) i.castSucc⟩

theorem OMinimalStructure.isDef_map_snoc {D : OMinimalStructure} {n k : ℕ}
    {g : (Fin n → ℝ) → (Fin k → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hg : D.IsDefinableMap Set.univ g) (hf : D.IsDefinableFun Set.univ f) :
    D.IsDefinableMap Set.univ (fun x ↦ Fin.snoc (g x) (f x)) :=
  OMinimalStructure.isDefinableMap_iff.mpr ⟨OMinimalStructure.IsDefinable.univ D n, fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa only [Fin.snoc_last] using hf
    · simpa only [Fin.snoc_castSucc] using (OMinimalStructure.isDefinableMap_iff.mp hg).2 i⟩

theorem OMinimalStructure.isDef_map_comp_init {D : OMinimalStructure} {n k : ℕ}
    {g : (Fin n → ℝ) → (Fin k → ℝ)} (hg : D.IsDefinableMap Set.univ g) :
    D.IsDefinableMap Set.univ (fun w : Fin (n + 1) → ℝ ↦ g (Fin.init w)) :=
  hg.comp (OMinimalStructure.isDef_map_init D n) (fun _ _ ↦ trivial)

theorem OMinimalStructure.isDef_fun_comp_init {D : OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) :
    D.IsDefinableFun Set.univ (fun w : Fin (n + 1) → ℝ ↦ f (Fin.init w)) :=
  hf.comp_map (OMinimalStructure.isDef_map_init D n) (fun _ _ ↦ trivial)

theorem OMinimalStructure.isDef_fun_last (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinableFun Set.univ (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n)) :=
  OMinimalStructure.IsDefinableFun.proj (OMinimalStructure.IsDefinable.univ D (n + 1)) (Fin.last n)

theorem OMinimalStructure.isDef_fun_const (D : OMinimalStructure) (n : ℕ) (c : ℝ) :
    D.IsDefinableFun Set.univ (fun _ : Fin n → ℝ ↦ c) :=
  OMinimalStructure.IsDefinableFun.const (OMinimalStructure.IsDefinable.univ D n) c

theorem OMinimalStructure.isDef_fun_proj (D : OMinimalStructure) {n : ℕ} (i : Fin n) :
    D.IsDefinableFun Set.univ (fun x : Fin n → ℝ ↦ x i) :=
  OMinimalStructure.IsDefinableFun.proj (OMinimalStructure.IsDefinable.univ D n) i

theorem OMinimalStructure.isDef_fun_lt {D : OMinimalStructure} {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) (hg : D.IsDefinableFun Set.univ g) :
    D.IsDefinable {x : Fin n → ℝ | f x < g x} := by
  have hm : D.IsDefinableMap Set.univ (fun x : Fin n → ℝ ↦ ![f x, g x]) :=
    OMinimalStructure.isDefinableMap_iff.mpr ⟨OMinimalStructure.IsDefinable.univ D n, fun j ↦ by
      fin_cases j <;> assumption⟩
  exact (OMinimalStructure.isDef_preimage_map hm
    (OMinimalStructure.IsDefinable.lt_coord D (0 : Fin 2) 1)).of_eq (by ext x; simp)

theorem OMinimalStructure.isDef_fun_le {D : OMinimalStructure} {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) (hg : D.IsDefinableFun Set.univ g) :
    D.IsDefinable {x : Fin n → ℝ | f x ≤ g x} :=
  (OMinimalStructure.isDef_fun_lt hg hf).compl.of_eq (by ext x; simp)

theorem OMinimalStructure.isDef_fun_eq {D : OMinimalStructure} {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) (hg : D.IsDefinableFun Set.univ g) :
    D.IsDefinable {x : Fin n → ℝ | f x = g x} :=
  ((OMinimalStructure.isDef_fun_le hf hg).inter
    (OMinimalStructure.isDef_fun_le hg hf)).of_eq (by ext x; simp [le_antisymm_iff])

theorem OMinimalStructure.isDef_exists_unique {D : OMinimalStructure} {n : ℕ}
    {P : (Fin n → ℝ) → ℝ → Prop}
    (hP : D.IsDefinable {w : Fin (n + 1) → ℝ | P (Fin.init w) (w (Fin.last n))}) :
    D.IsDefinable {x : Fin n → ℝ | ∃! y : ℝ, P x y} := by
  have hex : D.IsDefinable {x : Fin n → ℝ | ∃ y : ℝ, P x y} :=
    OMinimalStructure.isDef_exists hP
  have hP1 : D.IsDefinable {v : Fin (n + 2) → ℝ |
      P (Fin.init (Fin.init v)) (Fin.init v (Fin.last n))} :=
    OMinimalStructure.isDef_preimage_map (OMinimalStructure.isDef_map_init D (n + 1)) hP
  have hP2 : D.IsDefinable {v : Fin (n + 2) → ℝ |
      P (Fin.init (Fin.init v)) (v (Fin.last (n + 1)))} :=
    OMinimalStructure.isDef_preimage_map
      (OMinimalStructure.isDef_map_snoc
        (OMinimalStructure.isDef_map_comp_init (OMinimalStructure.isDef_map_init D n))
        (OMinimalStructure.isDef_fun_last D (n + 1)))
      hP |>.of_eq (by ext v; simp)
  have heq : D.IsDefinable {v : Fin (n + 2) → ℝ |
      Fin.init v (Fin.last n) = v (Fin.last (n + 1))} :=
    OMinimalStructure.isDef_fun_eq
      (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D n))
      (OMinimalStructure.isDef_fun_last D (n + 1))
  have hun : D.IsDefinable {x : Fin n → ℝ | ∀ y₁ y₂ : ℝ, P x y₁ → P x y₂ → y₁ = y₂} :=
    OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_forall <|
      OMinimalStructure.isDef_imp hP1 (OMinimalStructure.isDef_imp hP2 heq)
  exact (hex.inter hun).of_eq (Set.ext fun x ↦ by
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨y, hy⟩, h⟩ ↦ ⟨y, hy, fun y' hy' ↦ h y' y hy' hy⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, fun y₁ y₂ h1 h2 ↦ (h y₁ h1).trans (h y₂ h2).symm⟩⟩)

theorem OMinimalStructure.isDef_fiber_const {D : OMinimalStructure} {n : ℕ}
    {S : Set (Fin (n + 1) → ℝ)} (hS : D.IsDefinable S) (x : Fin n → ℝ) :
    D.IsDefinable {v : Fin 1 → ℝ | Fin.snoc x (v 0) ∈ S} := by
  have hx : D.IsDefinableMap Set.univ (fun _ : Fin 1 → ℝ ↦ x) :=
    OMinimalStructure.isDefinableMap_iff.mpr
      ⟨OMinimalStructure.IsDefinable.univ D 1,
       fun i ↦ OMinimalStructure.isDef_fun_const D 1 (x i)⟩
  exact OMinimalStructure.isDef_preimage_map
    (OMinimalStructure.isDef_map_snoc hx (OMinimalStructure.isDef_fun_proj D (0 : Fin 1))) hS

theorem fin_append_snoc {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (t : ℝ) :
    Fin.append x (Fin.snoc y t) = Fin.snoc (Fin.append x y) t := by
  ext r
  refine Fin.lastCases ?_ (fun r' ↦ ?_) r
  · have h1 : (Fin.last (n + m) : Fin (n + (m + 1))) = Fin.natAdd n (Fin.last m) := by ext; simp
    rw [Fin.snoc_last]
    change Fin.append x (Fin.snoc y t) (Fin.last (n + m)) = t
    rw [h1, Fin.append_right, Fin.snoc_last]
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r'
    · have h1 : (Fin.castAdd m i).castSucc = Fin.castAdd (m + 1) i := by ext; simp
      rw [Fin.snoc_castSucc, Fin.append_left]
      change Fin.append x (Fin.snoc y t) (Fin.castAdd m i).castSucc = x i
      rw [h1, Fin.append_left]
    · have h1 : (Fin.natAdd n j).castSucc = Fin.natAdd n j.castSucc := by ext; simp
      rw [Fin.snoc_castSucc, Fin.append_right]
      change Fin.append x (Fin.snoc y t) (Fin.natAdd n j).castSucc = y j
      rw [h1, Fin.append_right, Fin.snoc_castSucc]

/-! ### 2. Definable Skolem Choice and 1D Local Continuity -/

private lemma definableFun_add_lang (D : OMinimalStructure) :
    (∅ : Set ℝ).DefinableFun D.lang (fun v : Fin 2 → ℝ ↦ v 0 + v 1) := by
  have hdef : D.IsDefinable {z : Fin 3 → ℝ | z 0 + z 1 = z 2} :=
    (OMinimalStructure.IsDefinable.poly_zero D
      (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2)).of_eq
      (by ext z; simp [sub_eq_zero])
  let R : (D.lang[[(∅ : Set ℝ)]]).Relations 3 := Sum.inl ⟨_, hdef⟩
  let ts : Fin 3 → (D.lang[[(∅ : Set ℝ)]]).Term (Option (Fin 2)) :=
    ![.var (some 0), .var (some 1), .var none]
  refine ⟨FirstOrder.Language.Relations.formula R ts, Set.ext fun w ↦ ?_⟩
  change (fun j : Fin 3 ↦ (ts j).realize w) ∈ {z : Fin 3 → ℝ | z 0 + z 1 = z 2} ↔
    w (some 0) + w (some 1) = w none
  simp [ts]

/-- Unary definable Skolem choice for any `Real.OMinimalStructure`. -/
theorem OMinimalStructure.exists_definableFun_skolem {D : OMinimalStructure} {n : ℕ}
    {R : Set (Fin (n + 1) → ℝ)} (hR : D.IsDefinable R) :
    ∃ s : (Fin n → ℝ) → ℝ, D.IsDefinableFun Set.univ s ∧
      ∀ x : Fin n → ℝ, (∃ y : ℝ, Fin.snoc x y ∈ R) → Fin.snoc x (s x) ∈ R := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
      invFun := Fin.lastCases (Sum.inr 0) Sum.inl
      left_inv := fun p ↦ by
        rcases p with i | j
        · simp
        · obtain rfl : j = 0 := Subsingleton.elim j 0; simp
      right_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
  let R' : Set (Fin n ⊕ Fin 1 → ℝ) := {w | w ∘ e.symm ∈ R}
  have hR' : (Set.univ : Set ℝ).Definable D.lang R' :=
    (OMinimalStructure.definable_lang_iff.mpr hR).preimage_comp e.symm
  have he_ex : ∃ e₀ ∈ D.lang.dcl ℝ (Set.univ : Set ℝ), (0 : ℝ) < e₀ :=
    ⟨1, FirstOrder.Language.Substructure.closure_subset_dcl _
      (FirstOrder.Language.Substructure.subset_closure (Set.mem_univ 1)), one_pos⟩
  obtain ⟨s, hs_def, hs_mem⟩ := FirstOrder.Language.exists_definableFun_skolem
    (definableFun_add_lang D) (fun z : ℝ ↦ ⟨z / 2, by ring⟩) he_ex hR'
  have hs_graph : D.IsDefinableFun Set.univ s := by
    rw [OMinimalStructure.isDefinableFun_iff]
    let g : Option (Fin n) → Fin (n + 1) := Option.elim' (Fin.last n) Fin.castSucc
    have hdef_fin : (Set.univ : Set ℝ).Definable D.lang
        {z : Fin (n + 1) → ℝ | z ∘ g ∈ s.tupleGraph} :=
      (hs_def : (Set.univ : Set ℝ).Definable D.lang s.tupleGraph).preimage_comp g
    refine (OMinimalStructure.definable_lang_iff.mp hdef_fin).of_eq (Set.ext fun z ↦ ?_)
    have hcomp : (z ∘ g) ∘ some = Fin.init z := rfl
    have hnone : (z ∘ g) none = z (Fin.last n) := rfl
    simp only [mem_ofPred_eq, mem_univ, true_and, Function.tupleGraph, hcomp, hnone, eq_comm]
  refine ⟨s, hs_graph, fun x ⟨y, hy⟩ ↦ ?_⟩
  have hsnoc_eq : ∀ u : ℝ, Sum.elim x ![u] ∘ e.symm = Fin.snoc x u := fun u ↦ funext fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [e]
  have hy' : Sum.elim x ![y] ∈ R' := by simpa only [R', mem_ofPred_eq, hsnoc_eq] using hy
  have hres := hs_mem x ⟨y, hy'⟩
  simpa only [R', mem_ofPred_eq, hsnoc_eq] using hres

/-- Multi-coordinate definable Skolem choice for any `Real.OMinimalStructure`. -/
theorem OMinimalStructure.exists_definableMap_skolem {D : OMinimalStructure} {n : ℕ} :
    ∀ (m : ℕ) {R : Set (Fin (n + m) → ℝ)}, D.IsDefinable R →
      ∃ s : (Fin n → ℝ) → (Fin m → ℝ), D.IsDefinableMap Set.univ s ∧
        ∀ x : Fin n → ℝ, (∃ y : Fin m → ℝ, Fin.append x y ∈ R) → Fin.append x (s x) ∈ R
  | 0, R, _ => by
    refine ⟨fun _ ↦ Fin.elim0,
      OMinimalStructure.isDefinableMap_iff.mpr ⟨OMinimalStructure.IsDefinable.univ D n,
        fun i ↦ Fin.elim0 i⟩,
      fun x ⟨y, hy⟩ ↦ ?_⟩
    rwa [Subsingleton.elim Fin.elim0 y]
  | m + 1, R, hR => by
    let R₁ : Set (Fin (n + m) → ℝ) := {z | ∃ t : ℝ, Fin.snoc z t ∈ R}
    have hR₁ : D.IsDefinable R₁ := hR.exists_snoc
    obtain ⟨s₁, hs₁_map, hs₁_wit⟩ := OMinimalStructure.exists_definableMap_skolem m hR₁
    have hlift_map : D.IsDefinableMap Set.univ
        (fun z : Fin (n + 1) → ℝ ↦
          Fin.snoc (Fin.append (Fin.init z) (s₁ (Fin.init z))) (z (Fin.last n))) := by
      refine OMinimalStructure.isDef_map_snoc ?_ (OMinimalStructure.isDef_fun_last D n)
      refine OMinimalStructure.isDefinableMap_iff.mpr
        ⟨OMinimalStructure.IsDefinable.univ D (n + 1), fun r ↦ ?_⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simpa only [Fin.append_left] using
          OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_proj D i)
      · simpa only [Fin.append_right] using
          OMinimalStructure.isDef_fun_comp_init
            ((OMinimalStructure.isDefinableMap_iff.mp hs₁_map).2 j)
    let R₂ : Set (Fin (n + 1) → ℝ) :=
      {z | Fin.snoc (Fin.append (Fin.init z) (s₁ (Fin.init z))) (z (Fin.last n)) ∈ R}
    have hR₂ : D.IsDefinable R₂ := OMinimalStructure.isDef_preimage_map hlift_map hR
    obtain ⟨s₂, hs₂_fun, hs₂_wit⟩ := OMinimalStructure.exists_definableFun_skolem hR₂
    refine ⟨fun x ↦ Fin.snoc (s₁ x) (s₂ x),
      OMinimalStructure.isDef_map_snoc hs₁_map hs₂_fun, fun x ⟨y, hy⟩ ↦ ?_⟩
    have hy_snoc : Fin.snoc (Fin.append x (Fin.init y)) (y (Fin.last m)) ∈ R := by
      rwa [← fin_append_snoc, Fin.snoc_init_self]
    obtain ⟨t, ht⟩ := hs₁_wit x ⟨Fin.init y, y (Fin.last m), hy_snoc⟩
    have ht₂ : Fin.snoc x t ∈ R₂ := by
      simpa only [R₂, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using ht
    have h2 : Fin.snoc x (s₂ x) ∈ R₂ := hs₂_wit x ⟨t, ht₂⟩
    rw [fin_append_snoc]
    simpa only [R₂, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using h2

/-- An infinite `D`-definable subset of `ℝ` contains a nonempty open interval `Set.Ioo a b`. -/
lemma OMinimalStructure.exists_Ioo_subset_of_infinite {D : OMinimalStructure} {S : Set ℝ}
    (hS : D.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ S}) (hinf : S.Infinite) :
    ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ S := by
  have hfu : S.IsFiniteUnionOfPointsAndIntervals := by
    have h1 := hS.isFiniteUnionOfPointsAndIntervals_fin_one
    have hset : {t : ℝ | ![t] ∈ {x : Fin 1 → ℝ | x 0 ∈ S}} = S := by ext t; simp
    rwa [hset] at h1
  have hne : (interior S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hfin : S.Finite := by
      simpa only [hemp, Set.sdiff_empty] using hfu.finite_sdiff_interior
    exact hinf hfin
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  refine ⟨x - ε, x + ε, by linarith, fun y hy ↦ interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Every `D`-definable unary function on `Set.Ioo a b` (`a < b`) is continuous on some nonempty
open subinterval `Set.Ioo c d ⊆ Set.Ioo a b`. -/
lemma OMinimalStructure.exists_subinterval_continuousOn {D : OMinimalStructure} {a b : ℝ}
    (hab : a < b) {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {x : Fin 1 → ℝ | a < x 0 ∧ x 0 < b} (fun x ↦ f (x 0))) :
    ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ ContinuousOn f (Set.Ioo c d) := by
  have hf_lang : D.lang.IsDefinable₁On Set.univ f (Set.Ioo a b) :=
    ⟨OMinimalStructure.definable_lang_iff.mpr hf.definable_domain,
      OMinimalStructure.definable_lang_iff.mpr (hf.of_eq <| Set.ext fun _ ↦ by
        simp only [mem_ofPred_eq, Set.mem_graphOn, Set.mem_Ioo, Fin.init, Fin.castSucc_zero,
          Fin.last]
        tauto)⟩
  obtain ⟨k, c, hc_mono, hc0, hclast, _, hcells⟩ :=
    FirstOrder.Language.exists_strictMono_partition_Ioo_of_isDefinable₁On hab hf_lang
  refine ⟨c (0 : Fin (k + 1)).castSucc, c (0 : Fin (k + 1)).succ, ?_,
    hc_mono (Fin.castSucc_lt_succ (i := 0)), ?_, (hcells 0).1⟩
  · simpa only [Fin.castSucc_zero, hc0] using le_rfl
  · rw [← hclast]
    exact hc_mono.monotone (Fin.le_last _)

end Real
