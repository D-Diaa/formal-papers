module

public import PaperLib.ModelTheory.GuardedFragment.Defs
public import PaperLib.ModelTheory.GuardedFragment.FiniteModel
import PaperLib.ModelTheory.GuardedFragment.TypeModel
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel

/-!
# Finite Model Property for $\mathrm{LFD}$ and the Guarded Fragment

This module proves the Finite Model Property for the Logic of Functional Dependence ($\mathrm{LFD}$)
(Koudijs, GandALF 2021) directly under standard Lean axioms via finite iterated wreath-product
covering graphs of finite $\mathrm{LFD}$ type models, derives its consequences for the Guarded
Fragment ($\mathrm{GF}$) and distinguished finite $\mathrm{LFD}$ models, and records base-case,
nontrivial dependence-witness, and unguarded sharpness theorems:

1. **Finite Model Property for $\mathrm{LFD}$ (`LFDFormula.lfd_hasFiniteModelProperty`)**:
   Every satisfiable $\mathrm{LFD}$ formula over a language $L$ and finite variable type $V$ admits
   a finite dependence model.
2. **Guarded-Fragment and Distinguished-Model Corollaries**:
   - `FirstOrder.Language.GFFormula.gf_hasFiniteModelProperty`: every satisfiable well-guarded
     $\mathrm{GF}$ formula has a finite standard $L$-model.
   - `FirstOrder.Language.GFFormula.gf_hasFiniteModel_of_realize`: any well-guarded $\mathrm{GF}$
     formula realized in a nonempty structure in any universe $z$ has a finite standard model.
   - `FirstOrder.Language.LFDFormula.exists_finite_distinguished_model_of_fmp`: every satisfiable
     $\mathrm{LFD}$ formula over a finite nonempty variable type admits a finite distinguished
     dependence model.
3. **Base Cases and Sharpness**:
   - `FirstOrder.Language.LFDFormula.hasFiniteModelProperty_of_isEmpty`: unconditional Finite Model
     Property for $\mathrm{LFD}$ when `[IsEmpty V]`.
   - `FirstOrder.Language.LFDFormula.exists_dep_finite_model_witness`: finite dependence model on
     `Fin 2` for an $\mathrm{LFD}$ formula with an essential dependence atom $D_{\{0\}} 1$.
   - `FirstOrder.Language.exists_unguarded_fo_infinite_only_witness`: hypothesis-sharpness of
     guarding via an unguarded first-order sentence satisfiable on $\mathbb{N}$ with no finite
     nonempty model.

## Main declarations

- `FirstOrder.Language.LFDFormula.lfd_hasFiniteModelProperty`
- `FirstOrder.Language.GFFormula.gf_hasFiniteModelProperty`
- `FirstOrder.Language.GFFormula.gf_hasFiniteModel_of_realize`
- `FirstOrder.Language.LFDFormula.exists_finite_distinguished_model_of_fmp`
- `FirstOrder.Language.LFDFormula.hasFiniteModelProperty_of_isEmpty`
- `FirstOrder.Language.LFDFormula.exists_dep_finite_model_witness`
- `FirstOrder.Language.exists_unguarded_fo_infinite_only_witness`
-/

namespace FirstOrder.Language

universe u v w w' z

section PrivateWreathCover

/-! ### Finite Iterated Wreath-Product Covering Graphs -/

private def Wreath : ℕ → Type
  | 0 => Unit
  | k + 1 => Wreath k × (Wreath k → ZMod 2)

private def wreathFinDec : (k : ℕ) → Fintype (Wreath k) × DecidableEq (Wreath k)
  | 0 => (inferInstanceAs (Fintype Unit), inferInstanceAs (DecidableEq Unit))
  | k + 1 =>
    let p := wreathFinDec k
    let _ : Fintype (Wreath k) := p.1
    let _ : DecidableEq (Wreath k) := p.2
    let hFinPi : Fintype (Wreath k → ZMod 2) := Pi.instFintype
    let hDecPi : DecidableEq (Wreath k → ZMod 2) := fun f g ↦
      decidable_of_iff (∀ x : Wreath k, f x = g x) funext_iff.symm
    (@instFintypeProd (Wreath k) (Wreath k → ZMod 2) p.1 hFinPi,
      @instDecidableEqProd (Wreath k) (Wreath k → ZMod 2) p.2 hDecPi)

@[instance_reducible]
private def wreathFintype (k : ℕ) : Fintype (Wreath k) := (wreathFinDec k).1

@[instance_reducible]
private def wreathDecidableEq (k : ℕ) : DecidableEq (Wreath k) := (wreathFinDec k).2

attribute [local instance] wreathFintype wreathDecidableEq

private def wreathZero : (k : ℕ) → Wreath k
  | 0 => ()
  | k + 1 => (wreathZero k, 0)

private def singleW {k : ℕ} (y : Wreath k) : Wreath k → ZMod 2 :=
  fun z ↦ if z = y then 1 else 0

private theorem singleW_self {k : ℕ} (y : Wreath k) : singleW y y = 1 := by
  simp [singleW]

private theorem singleW_of_ne {k : ℕ} {y z : Wreath k} (h : z ≠ y) : singleW y z = 0 := by
  simp [singleW, h]

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private theorem zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private theorem zmod2_ne_iff_add_eq_one (x y : ZMod 2) : x ≠ y ↔ x + y = 1 := by
  revert x y; decide

private theorem fun_zmod2_add_self {α : Type*} (v : α → ZMod 2) : v + v = 0 :=
  funext fun x ↦ zmod2_add_self (v x)

private theorem finset_sum_apply_zmod2 {ι α : Type*} (s : Finset ι)
    (f : ι → α → ZMod 2) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_singleW_diff {k : ℕ} (v v' : Wreath k → ZMod 2) :
    v + ∑ z ∈ Finset.univ.filter (fun z ↦ v z ≠ v' z), singleW z = v' := by
  ext x
  rw [Pi.add_apply, finset_sum_apply_zmod2]
  have hSum : (∑ z ∈ Finset.univ.filter (fun z ↦ v z ≠ v' z), singleW z x) =
      if v x ≠ v' x then (1 : ZMod 2) else 0 := by
    by_cases h : v x ≠ v' x
    · have hx : x ∈ Finset.univ.filter (fun z ↦ v z ≠ v' z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
      rw [← Finset.add_sum_erase _ _ hx]
      have hZero :
          (∑ z ∈ (Finset.univ.filter (fun z ↦ v z ≠ v' z)).erase x, singleW z x) = 0 := by
        refine Finset.sum_eq_zero fun z hz ↦ singleW_of_ne (Finset.ne_of_mem_erase hz).symm
      rw [hZero, add_zero, singleW_self]
      simp [h]
    · have hZero : (∑ z ∈ Finset.univ.filter (fun z ↦ v z ≠ v' z), singleW z x) = 0 := by
        refine Finset.sum_eq_zero fun z hz ↦ singleW_of_ne ?_
        intro hEq
        exact h (hEq ▸ (Finset.mem_filter.mp hz).2)
      rw [hZero]
      simp [h]
  rw [hSum]
  by_cases h : v x ≠ v' x
  · rw [ite_eq_left h]
    have h1 : v x + v' x = 1 := (zmod2_ne_iff_add_eq_one (v x) (v' x)).mp h
    rw [← h1, ← add_assoc, zmod2_add_self, zero_add]
  · rw [ite_eq_right h, add_zero]
    exact not_ne_iff.mp h

private def Wreath.act : {k : ℕ} → Fin k → Wreath k → Wreath k
  | 0, i, _ => Fin.elim0 i
  | _ + 1, i, g =>
    Fin.lastCases
      (g.1, g.2 + singleW g.1)
      (fun j ↦ (Wreath.act j g.1, g.2))
      i

private theorem Wreath.act_last {k : ℕ} (g : Wreath (k + 1)) :
    Wreath.act (Fin.last k) g = (g.1, g.2 + singleW g.1) := by
  dsimp only [Wreath.act]
  exact Fin.lastCases_last

private theorem Wreath.act_castSucc {k : ℕ} (j : Fin k) (g : Wreath (k + 1)) :
    Wreath.act j.castSucc g = (Wreath.act j g.1, g.2) := by
  dsimp only [Wreath.act]
  exact Fin.lastCases_castSucc j

private theorem Wreath.act_involutive :
    ∀ {k : ℕ} (i : Fin k) (g : Wreath k), Wreath.act i (Wreath.act i g) = g
  | 0, i, _ => Fin.elim0 i
  | k + 1, i, g => by
    refine Fin.lastCases ?_ ?_ i
    · rw [Wreath.act_last, Wreath.act_last]
      refine Prod.ext rfl ?_
      rw [add_assoc, fun_zmod2_add_self, add_zero]
    · intro j
      rw [Wreath.act_castSucc, Wreath.act_castSucc]
      exact Prod.ext (Wreath.act_involutive j g.1) rfl

private def Step1 {k : ℕ} (S : Set (Fin k)) (g g' : Wreath k) : Prop :=
  ∃ i ∈ S, g' = Wreath.act i g

private def Reach1 {k : ℕ} (S : Set (Fin k)) : Wreath k → Wreath k → Prop :=
  Relation.ReflTransGen (Step1 S)

private theorem reach1_symm {k : ℕ} {S : Set (Fin k)} {g g' : Wreath k}
    (h : Reach1 S g g') : Reach1 S g' g := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨i, hi, rfl⟩
    exact Relation.ReflTransGen.head ⟨i, hi, (Wreath.act_involutive i b).symm⟩ ih

private theorem reach1_fst {k : ℕ} {S : Set (Fin (k + 1))} {g g' : Wreath (k + 1)}
    (h : Reach1 S g g') : Reach1 (Fin.castSucc ⁻¹' S) g.1 g'.1 := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨i, hi, rfl⟩
    refine Fin.lastCases ?_ ?_ i hi
    · intro _
      rw [Wreath.act_last]
      exact ih
    · intro j hj
      rw [Wreath.act_castSucc]
      exact Relation.ReflTransGen.tail ih ⟨j, hj, rfl⟩

private theorem reach1_lift_fst {k : ℕ} {S : Set (Fin (k + 1))} {y y' : Wreath k}
    (v : Wreath k → ZMod 2) (h : Reach1 (Fin.castSucc ⁻¹' S) y y') :
    Reach1 S (y, v) (y', v) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨j, hj, rfl⟩
    refine Relation.ReflTransGen.tail ih ⟨j.castSucc, hj, ?_⟩
    exact (Wreath.act_castSucc j ((b, v) : Wreath (k + 1))).symm

private theorem reach1_last_mem_of_snd_ne {k : ℕ} {S : Set (Fin (k + 1))}
    {y y' : Wreath k} {v v' : Wreath k → ZMod 2}
    (h : Reach1 S (y, v) (y', v')) (hne : v ≠ v') : Fin.last k ∈ S := by
  by_contra hNot
  have hEq : v = v' := by
    suffices ∀ g : Wreath (k + 1), Reach1 S (y, v) g → v = g.2 from this (y', v') h
    intro g hg
    induction hg with
    | refl => rfl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨i, hi, rfl⟩
      refine Fin.lastCases ?_ ?_ i hi
      · intro hLast; exact False.elim (hNot hLast)
      · intro j _; rw [Wreath.act_castSucc]; exact ih
  exact hne hEq

private theorem reach1_fst_of_snd_ne_at {k : ℕ} {S : Set (Fin (k + 1))}
    {y y' z : Wreath k} {v v' : Wreath k → ZMod 2}
    (h : Reach1 S (y, v) (y', v')) (hne : v z ≠ v' z) :
    Reach1 (Fin.castSucc ⁻¹' S) y z := by
  have hInv : ∀ g : Wreath (k + 1), Reach1 S (y, v) g →
      Reach1 (Fin.castSucc ⁻¹' S) y g.1 ∧
        (¬ Reach1 (Fin.castSucc ⁻¹' S) y z → g.2 z = v z) := by
    intro g hg
    induction hg with
    | refl => exact ⟨.refl, fun _ ↦ rfl⟩
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨i, hi, rfl⟩
      refine Fin.lastCases ?_ ?_ i hi
      · intro _
        rw [Wreath.act_last]
        refine ⟨ih.1, fun hnz ↦ ?_⟩
        have hbz : z ≠ b.1 := fun hEq ↦ hnz (hEq ▸ ih.1)
        simp [singleW_of_ne hbz, ih.2 hnz]
      · intro j hj
        rw [Wreath.act_castSucc]
        exact ⟨Relation.ReflTransGen.tail ih.1 ⟨j, hj, rfl⟩, ih.2⟩
  by_contra hnz
  exact hne ((hInv (y', v') h).2 hnz).symm

private theorem reach1_flip_finset {k : ℕ} {S : Set (Fin (k + 1))}
    (hLast : Fin.last k ∈ S) (D : Finset (Wreath k))
    (y : Wreath k) (v : Wreath k → ZMod 2)
    (hD : ∀ z ∈ D, Reach1 (Fin.castSucc ⁻¹' S) y z) :
    Reach1 S (y, v) (y, v + ∑ z ∈ D, singleW z) := by
  induction D using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    exact .refl
  | @insert z₀ D hz₀ ih =>
    rw [Finset.sum_insert hz₀, ← add_assoc]
    have hyz : Reach1 (Fin.castSucc ⁻¹' S) y z₀ := hD z₀ (Finset.mem_insert_self z₀ D)
    have h1 : Reach1 S (y, v) (z₀, v) := reach1_lift_fst v hyz
    have h2 : Reach1 S (z₀, v) (z₀, v + singleW z₀) :=
      Relation.ReflTransGen.single ⟨Fin.last k, hLast, (Wreath.act_last (z₀, v)).symm⟩
    have h3 : Reach1 S (z₀, v + singleW z₀) (y, v + singleW z₀) :=
      reach1_lift_fst (v + singleW z₀) (reach1_symm hyz)
    have h4 : Reach1 S (y, v + singleW z₀)
        (y, v + singleW z₀ + ∑ z ∈ D, singleW z) :=
      ih (v + singleW z₀) (fun z hz ↦ hD z (Finset.mem_insert_of_mem hz))
    exact h1.trans (h2.trans (h3.trans h4))

private theorem reach1_inter :
    ∀ {k : ℕ} {S₁ S₂ : Set (Fin k)} {g g' : Wreath k},
      Reach1 S₁ g g' → Reach1 S₂ g g' → Reach1 (S₁ ∩ S₂) g g'
  | 0, _, _, (), (), _, _ => .refl
  | k + 1, S₁, S₂, (y, v), (y', v'), h₁, h₂ => by
    have hFst : Reach1 (Fin.castSucc ⁻¹' (S₁ ∩ S₂)) y y' :=
      reach1_inter (reach1_fst h₁) (reach1_fst h₂)
    by_cases hvv : v = v'
    · subst hvv
      exact reach1_lift_fst v hFst
    · have hLast : Fin.last k ∈ S₁ ∩ S₂ :=
        ⟨reach1_last_mem_of_snd_ne h₁ hvv, reach1_last_mem_of_snd_ne h₂ hvv⟩
      let D : Finset (Wreath k) := Finset.univ.filter (fun z ↦ v z ≠ v' z)
      have hD : ∀ z ∈ D, Reach1 (Fin.castSucc ⁻¹' (S₁ ∩ S₂)) y z := by
        intro z hz
        have hne : v z ≠ v' z := (Finset.mem_filter.mp hz).2
        exact reach1_inter (reach1_fst_of_snd_ne_at h₁ hne) (reach1_fst_of_snd_ne_at h₂ hne)
      have hFlip : Reach1 (S₁ ∩ S₂) (y, v) (y, v') := by
        simpa [D, sum_singleW_diff v v'] using reach1_flip_finset hLast D y v hD
      exact hFlip.trans (reach1_lift_fst v' hFst)

private theorem reach1_biInter {C : Type*} {k : ℕ} (W : Finset C) (E : C → Set (Fin k))
    {g g' : Wreath k} (hUniv : Reach1 Set.univ g g')
    (hW : ∀ c ∈ W, Reach1 (E c) g g') :
    Reach1 {i : Fin k | ∀ c ∈ W, i ∈ E c} g g' := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    simpa using hUniv
  | @insert c W _ ih =>
    have h1 : Reach1 (E c) g g' := hW c (Finset.mem_insert_self c W)
    have h2 : Reach1 {i : Fin k | ∀ d ∈ W, i ∈ E d} g g' :=
      ih (fun d hd ↦ hW d (Finset.mem_insert_of_mem hd))
    have hEq : E c ∩ {i : Fin k | ∀ d ∈ W, i ∈ E d} =
        {i : Fin k | ∀ d ∈ insert c W, i ∈ E d} := by
      ext i
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
    rw [← hEq]
    exact reach1_inter h1 h2

/-! ### Multi-Vertex Graph Reachability over Iterated Wreath Products -/

private def GraphStep {U : Type*} {k : ℕ} (e : Fin k → U × U) (S : Set (Fin k))
    (x y : U × Wreath k) : Prop :=
  ∃ i ∈ S, y.2 = Wreath.act i x.2 ∧
    ((x.1 = (e i).1 ∧ y.1 = (e i).2) ∨ (x.1 = (e i).2 ∧ y.1 = (e i).1))

private def GraphReach {U : Type*} {k : ℕ} (e : Fin k → U × U) (S : Set (Fin k)) :
    U × Wreath k → U × Wreath k → Prop :=
  Relation.ReflTransGen (GraphStep e S)

private theorem graphReach_symm {U : Type*} {k : ℕ} {e : Fin k → U × U} {S : Set (Fin k)}
    {x y : U × Wreath k} (h : GraphReach e S x y) : GraphReach e S y x := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨i, hi, hact, hEnd⟩
    have hStep : GraphStep e S c b :=
      ⟨i, hi, by rw [hact, Wreath.act_involutive], hEnd.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩)
        (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
    exact Relation.ReflTransGen.head hStep ih

private theorem graphReach_mono {U : Type*} {k : ℕ} {e : Fin k → U × U} {S T : Set (Fin k)}
    (hST : S ⊆ T) {x y : U × Wreath k} (h : GraphReach e S x y) : GraphReach e T x y := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨i, hi, h1, h2⟩
    exact Relation.ReflTransGen.tail ih ⟨i, hST hi, h1, h2⟩

private theorem graphReach_snd {U : Type*} {k : ℕ} {e : Fin k → U × U} {S : Set (Fin k)}
    {x y : U × Wreath k} (h : GraphReach e S x y) : Reach1 S x.2 y.2 := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨i, hi, hact, _⟩
    exact Relation.ReflTransGen.tail ih ⟨i, hi, hact⟩

private theorem graphReach_lift_prev {U : Type*} {k : ℕ} {e : Fin (k + 1) → U × U}
    {S : Set (Fin (k + 1))} {p q : U × Wreath k} (v : Wreath k → ZMod 2)
    (h : GraphReach (e ∘ Fin.castSucc) (Fin.castSucc ⁻¹' S) p q) :
    GraphReach e S (p.1, (p.2, v)) (q.1, (q.2, v)) := by
  induction h with
  | refl => exact .refl
  | @tail r s _ hrs ih =>
    rcases hrs with ⟨j, hj, hact, hEnd⟩
    refine Relation.ReflTransGen.tail ih ⟨j.castSucc, hj, ?_, hEnd⟩
    rw [Wreath.act_castSucc j ((r.2, v) : Wreath (k + 1))]
    exact Prod.ext hact rfl

private theorem graphReach_shift_snd {U : Type*} {k : ℕ} {e : Fin (k + 1) → U × U}
    {S : Set (Fin (k + 1))} (δ : Wreath k → ZMod 2)
    {x y : U × Wreath (k + 1)} (h : GraphReach e S x y) :
    GraphReach e S (x.1, (x.2.1, x.2.2 + δ)) (y.1, (y.2.1, y.2.2 + δ)) := by
  induction h with
  | refl => exact .refl
  | @tail p q _ hpq ih =>
    rcases hpq with ⟨i, hi, hact, hEnd⟩
    refine Relation.ReflTransGen.tail ih ⟨i, hi, ?_, hEnd⟩
    refine Fin.lastCases ?_ ?_ i hact
    · intro hact'
      rw [Wreath.act_last] at hact'
      rw [Wreath.act_last ((p.2.1, p.2.2 + δ) : Wreath (k + 1))]
      have h1 : q.2.1 = p.2.1 := by rw [hact']
      have h2 : q.2.2 = p.2.2 + singleW p.2.1 := by rw [hact']
      refine Prod.ext h1 ?_
      rw [h2, add_right_comm]
    · intro j hact'
      rw [Wreath.act_castSucc] at hact'
      rw [Wreath.act_castSucc j ((p.2.1, p.2.2 + δ) : Wreath (k + 1))]
      have h1 : q.2.1 = Wreath.act j p.2.1 := by rw [hact']
      have h2 : q.2.2 = p.2.2 := by rw [hact']
      exact Prod.ext h1 (by rw [h2])

private theorem graphReach_homology_inv {U : Type*} {k : ℕ} {M : Type*} [AddCommGroup M]
    (h2 : ∀ x : M, x + x = 0)
    (e : Fin (k + 1) → U × U) (c : U × Wreath k → M)
    (hc : ∀ p q : U × Wreath k, GraphStep (e ∘ Fin.castSucc) Set.univ p q → c p = c q)
    {x y : U × Wreath (k + 1)} (h : GraphReach e Set.univ x y) :
    c (x.1, x.2.1) +
        ∑ z : Wreath k, (if x.2.2 z = 1 then c ((e (Fin.last k)).1, z) + c ((e (Fin.last k)).2, z)
          else 0) =
      c (y.1, y.2.1) +
        ∑ z : Wreath k, (if y.2.2 z = 1 then c ((e (Fin.last k)).1, z) + c ((e (Fin.last k)).2, z)
          else 0) := by
  let u := (e (Fin.last k)).1
  let w := (e (Fin.last k)).2
  let t : Wreath k → M := fun z ↦ c (u, z) + c (w, z)
  change c (x.1, x.2.1) + ∑ z, (if x.2.2 z = 1 then t z else 0) =
    c (y.1, y.2.1) + ∑ z, (if y.2.2 z = 1 then t z else 0)
  induction h with
  | refl => rfl
  | @tail p q _ hpq ih =>
    rw [ih]
    rcases hpq with ⟨i, _, hact, hEnd⟩
    refine Fin.lastCases ?_ ?_ i hact hEnd
    · intro hact' hEnd'
      rw [Wreath.act_last] at hact'
      have h1 : q.2.1 = p.2.1 := by rw [hact']
      have h2' : q.2.2 = p.2.2 + singleW p.2.1 := by rw [hact']
      have hSum : (∑ z : Wreath k, if q.2.2 z = 1 then t z else 0) =
          (∑ z : Wreath k, if p.2.2 z = 1 then t z else 0) + t p.2.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.2.1),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p.2.1)]
        have hRest : (∑ z ∈ Finset.univ.erase p.2.1, if q.2.2 z = 1 then t z else 0) =
            ∑ z ∈ Finset.univ.erase p.2.1, if p.2.2 z = 1 then t z else 0 := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hne : z ≠ p.2.1 := Finset.ne_of_mem_erase hz
          rw [h2', Pi.add_apply, singleW_of_ne hne, add_zero]
        rw [hRest, h2', Pi.add_apply, singleW_self]
        rcases zmod2_zero_or_one (p.2.2 p.2.1) with hv0 | hv1
        · rw [hv0, zero_add]
          have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
          simp only [↓reduceIte, h01, zero_add]
          abel
        · have h11 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
          have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
          rw [hv1, h11]
          simp only [h01, ↓reduceIte, zero_add]
          rw [add_assoc, add_comm (∑ z ∈ Finset.univ.erase p.2.1, _) (t p.2.1),
            ← add_assoc, h2 (t p.2.1), zero_add]
      rw [hSum, h1]
      rcases hEnd' with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · change c (p.1, p.2.1) + _ = c (q.1, p.2.1) + (_ + (c (u, p.2.1) + c (w, p.2.1)))
        rw [hp, hq]
        have hCancel : c (w, p.2.1) + (c (u, p.2.1) + c (w, p.2.1)) = c (u, p.2.1) := by
          rw [add_comm (c (u, p.2.1)) (c (w, p.2.1)), ← add_assoc, h2, zero_add]
        calc c (u, p.2.1) + ∑ z, (if p.2.2 z = 1 then t z else 0)
            = (c (w, p.2.1) + (c (u, p.2.1) + c (w, p.2.1))) +
                ∑ z, (if p.2.2 z = 1 then t z else 0) := by rw [hCancel]
          _ = c (w, p.2.1) + ((∑ z, if p.2.2 z = 1 then t z else 0) +
                (c (u, p.2.1) + c (w, p.2.1))) := by abel
      · change c (p.1, p.2.1) + _ = c (q.1, p.2.1) + (_ + (c (u, p.2.1) + c (w, p.2.1)))
        rw [hp, hq]
        have hCancel : c (u, p.2.1) + (c (u, p.2.1) + c (w, p.2.1)) = c (w, p.2.1) := by
          rw [← add_assoc, h2, zero_add]
        calc c (w, p.2.1) + ∑ z, (if p.2.2 z = 1 then t z else 0)
            = (c (u, p.2.1) + (c (u, p.2.1) + c (w, p.2.1))) +
                ∑ z, (if p.2.2 z = 1 then t z else 0) := by rw [hCancel]
          _ = c (u, p.2.1) + ((∑ z, if p.2.2 z = 1 then t z else 0) +
                (c (u, p.2.1) + c (w, p.2.1))) := by abel
    · intro j hact' hEnd'
      rw [Wreath.act_castSucc] at hact'
      have h1 : q.2.1 = Wreath.act j p.2.1 := by rw [hact']
      have h2' : q.2.2 = p.2.2 := by rw [hact']
      have hEqc : c (p.1, p.2.1) = c (q.1, q.2.1) :=
        hc (p.1, p.2.1) (q.1, q.2.1) ⟨j, trivial, h1, hEnd'⟩
      rw [hEqc, h2']

private theorem graphReach_homology_diff {U : Type*} {k : ℕ} {M : Type*} [AddCommGroup M]
    (h2 : ∀ x : M, x + x = 0)
    (e : Fin (k + 1) → U × U) (c : U × Wreath k → M)
    (hc : ∀ p q : U × Wreath k, GraphStep (e ∘ Fin.castSucc) Set.univ p q → c p = c q)
    {a b : U} {y y' : Wreath k} {v v' : Wreath k → ZMod 2}
    (h : GraphReach e Set.univ (a, (y, v)) (b, (y', v'))) :
    c (a, y) + c (b, y') +
      ∑ z ∈ Finset.univ.filter (fun z ↦ v z ≠ v' z),
        (c ((e (Fin.last k)).1, z) + c ((e (Fin.last k)).2, z)) = 0 := by
  let t : Wreath k → M := fun z ↦ c ((e (Fin.last k)).1, z) + c ((e (Fin.last k)).2, z)
  have hInv := graphReach_homology_inv h2 e c hc h
  have hAdd : (c (a, y) + ∑ z, if v z = 1 then t z else 0) +
      (c (b, y') + ∑ z, if v' z = 1 then t z else 0) = 0 := by
    rw [hInv, h2]
  have hSum : (∑ z : Wreath k, if v z = 1 then t z else 0) +
      (∑ z : Wreath k, if v' z = 1 then t z else 0) =
      ∑ z ∈ Finset.univ.filter (fun z ↦ v z ≠ v' z), t z := by
    rw [← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases zmod2_zero_or_one (v z) with h0 | h1 <;>
      rcases zmod2_zero_or_one (v' z) with h0' | h1'
    · simp [h0, h0', h01]
    · simp [h0, h1', h01]
    · simp [h1, h0', h01.symm]
    · simp [h1, h1', h2]
  calc c (a, y) + c (b, y') + ∑ z ∈ Finset.univ.filter (fun z ↦ v z ≠ v' z), t z
      = c (a, y) + c (b, y') + ((∑ z, if v z = 1 then t z else 0) +
          (∑ z, if v' z = 1 then t z else 0)) := by rw [hSum]
    _ = (c (a, y) + ∑ z, if v z = 1 then t z else 0) +
          (c (b, y') + ∑ z, if v' z = 1 then t z else 0) := by abel
    _ = 0 := hAdd

private def collapseVertex {U : Type*} [DecidableEq U] (u w x : U) : U :=
  if x = w then u else x

private theorem collapseVertex_left {U : Type*} [DecidableEq U] (u w : U) :
    collapseVertex u w u = u := by
  unfold collapseVertex; split_ifs with h <;> simp [h]

private theorem collapseVertex_right {U : Type*} [DecidableEq U] (u w : U) :
    collapseVertex u w w = u := by
  simp [collapseVertex]

private theorem collapseVertex_eq_iff {U : Type*} [DecidableEq U] (u w x y : U) :
    collapseVertex u w x = collapseVertex u w y ↔
      x = y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
  unfold collapseVertex
  split_ifs with hx hy hy <;> subst_vars <;> tauto

private def collapseEdges {U : Type*} [DecidableEq U] {k : ℕ} (e : Fin (k + 1) → U × U) :
    Fin k → U × U :=
  let q := collapseVertex (e (Fin.last k)).1 (e (Fin.last k)).2
  fun j ↦ (q (e j.castSucc).1, q (e j.castSucc).2)

private theorem graphReach_quot_proj {U : Type*} [DecidableEq U] {k : ℕ}
    (e : Fin (k + 1) → U × U) {x y : U × Wreath (k + 1)}
    (h : GraphReach e Set.univ x y) :
    GraphReach (collapseEdges e) Set.univ
      (collapseVertex (e (Fin.last k)).1 (e (Fin.last k)).2 x.1, x.2.1)
      (collapseVertex (e (Fin.last k)).1 (e (Fin.last k)).2 y.1, y.2.1) := by
  let u := (e (Fin.last k)).1
  let w := (e (Fin.last k)).2
  let q := collapseVertex u w
  induction h with
  | refl => exact .refl
  | @tail p r _ hpr ih =>
    rcases hpr with ⟨i, _, hact, hEnd⟩
    refine Fin.lastCases ?_ ?_ i hact hEnd
    · intro hact' hEnd'
      rw [Wreath.act_last] at hact'
      have h1 : r.2.1 = p.2.1 := by rw [hact']
      have hq : q p.1 = q r.1 := by
        rcases hEnd' with ⟨hp, hr⟩ | ⟨hp, hr⟩
        · rw [hp, hr]; exact (collapseVertex_left u w).trans (collapseVertex_right u w).symm
        · rw [hp, hr]; exact (collapseVertex_right u w).trans (collapseVertex_left u w).symm
      change GraphReach (collapseEdges e) Set.univ (q x.1, x.2.1) (q r.1, r.2.1)
      rw [← hq, h1]
      exact ih
    · intro j hact' hEnd'
      rw [Wreath.act_castSucc] at hact'
      have h1 : r.2.1 = Wreath.act j p.2.1 := by rw [hact']
      refine Relation.ReflTransGen.tail ih ⟨j, trivial, h1, ?_⟩
      rcases hEnd' with ⟨hp, hr⟩ | ⟨hp, hr⟩
      · exact Or.inl ⟨by simp [collapseEdges, hp], by simp [collapseEdges, hr]⟩
      · exact Or.inr ⟨by simp [collapseEdges, hp], by simp [collapseEdges, hr]⟩

private theorem graphReach_quot_of_snd_ne_at {U : Type*} [DecidableEq U] {k : ℕ}
    (e : Fin (k + 1) → U × U) {a b : U} {y y' z : Wreath k} {v v' : Wreath k → ZMod 2}
    (h : GraphReach e Set.univ (a, (y, v)) (b, (y', v'))) (hne : v z ≠ v' z) :
    GraphReach (collapseEdges e) Set.univ
      (collapseVertex (e (Fin.last k)).1 (e (Fin.last k)).2 a, y)
      ((e (Fin.last k)).1, z) := by
  let u := (e (Fin.last k)).1
  let w := (e (Fin.last k)).2
  let q := collapseVertex u w
  have hInv : ∀ r : U × Wreath (k + 1), GraphReach e Set.univ (a, (y, v)) r →
      GraphReach (collapseEdges e) Set.univ (q a, y) (q r.1, r.2.1) ∧
        (¬ GraphReach (collapseEdges e) Set.univ (q a, y) (u, z) → r.2.2 z = v z) := by
    intro r hr
    induction hr with
    | refl => exact ⟨.refl, fun _ ↦ rfl⟩
    | @tail p r _ hpr ih =>
      rcases hpr with ⟨i, _, hact, hEnd⟩
      refine Fin.lastCases ?_ ?_ i hact hEnd
      · intro hact' hEnd'
        rw [Wreath.act_last] at hact'
        have h1 : r.2.1 = p.2.1 := by rw [hact']
        have h2 : r.2.2 = p.2.2 + singleW p.2.1 := by rw [hact']
        have hqp : q p.1 = u := by
          rcases hEnd' with ⟨hp, _⟩ | ⟨hp, _⟩
          · rw [hp]; exact collapseVertex_left u w
          · rw [hp]; exact collapseVertex_right u w
        have hqr : q r.1 = u := by
          rcases hEnd' with ⟨_, hr⟩ | ⟨_, hr⟩
          · rw [hr]; exact collapseVertex_right u w
          · rw [hr]; exact collapseVertex_left u w
        refine ⟨by rw [h1, hqr, ← hqp]; exact ih.1, fun hnz ↦ ?_⟩
        have hne_z : z ≠ p.2.1 := by
          intro hEq
          apply hnz
          rw [hEq, ← hqp]
          exact ih.1
        rw [h2, Pi.add_apply, singleW_of_ne hne_z, add_zero]
        exact ih.2 hnz
      · intro j hact' hEnd'
        rw [Wreath.act_castSucc] at hact'
        have h1 : r.2.1 = Wreath.act j p.2.1 := by rw [hact']
        have h2 : r.2.2 = p.2.2 := by rw [hact']
        have hStep : GraphStep (collapseEdges e) Set.univ (q p.1, p.2.1) (q r.1, r.2.1) := by
          refine ⟨j, trivial, h1, ?_⟩
          rcases hEnd' with ⟨hp, hr⟩ | ⟨hp, hr⟩
          · exact Or.inl ⟨by simp [collapseEdges, q, u, w, hp],
              by simp [collapseEdges, q, u, w, hr]⟩
          · exact Or.inr ⟨by simp [collapseEdges, q, u, w, hp],
              by simp [collapseEdges, q, u, w, hr]⟩
        exact ⟨Relation.ReflTransGen.tail ih.1 hStep, fun hnz ↦ by rw [h2]; exact ih.2 hnz⟩
  by_contra hnz
  exact hne ((hInv (b, (y', v')) h).2 hnz).symm

private theorem graphReach_eq_collapse_step {U : Type*} [DecidableEq U] {k : ℕ}
    {e : Fin (k + 1) → U × U} {S : Set (Fin (k + 1))} (hLast : Fin.last k ∈ S)
    {p₁ p₂ : U} (hq : collapseVertex (e (Fin.last k)).1 (e (Fin.last k)).2 p₁ =
      collapseVertex (e (Fin.last k)).1 (e (Fin.last k)).2 p₂)
    (x : Wreath k) (v : Wreath k → ZMod 2) :
    ∃ v' : Wreath k → ZMod 2, GraphReach e S (p₁, (x, v)) (p₂, (x, v')) := by
  rw [collapseVertex_eq_iff] at hq
  rcases hq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨v, .refl⟩
  · exact ⟨v + singleW x,
      Relation.ReflTransGen.single
        ⟨Fin.last k, hLast, (Wreath.act_last (x, v)).symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨v + singleW x,
      Relation.ReflTransGen.single
        ⟨Fin.last k, hLast, (Wreath.act_last (x, v)).symm, Or.inr ⟨rfl, rfl⟩⟩⟩

private theorem graphReach_lift_quot {U : Type*} [DecidableEq U] {k : ℕ}
    {e : Fin (k + 1) → U × U} {S : Set (Fin (k + 1))} (hLast : Fin.last k ∈ S)
    {p q' : U × Wreath k}
    (h : GraphReach (collapseEdges e) (Fin.castSucc ⁻¹' S) p q') :
    ∀ (a b : U) (v : Wreath k → ZMod 2),
      collapseVertex (e (Fin.last k)).1 (e (Fin.last k)).2 a = p.1 →
      collapseVertex (e (Fin.last k)).1 (e (Fin.last k)).2 b = q'.1 →
      ∃ v' : Wreath k → ZMod 2, GraphReach e S (a, (p.2, v)) (b, (q'.2, v')) := by
  let u := (e (Fin.last k)).1
  let w := (e (Fin.last k)).2
  let q := collapseVertex u w
  induction h with
  | refl =>
    intro a b v ha hb
    exact graphReach_eq_collapse_step hLast (ha.trans hb.symm) p.2 v
  | @tail r s _ hrs ih =>
    intro a b v ha hb
    rcases hrs with ⟨j, hj, hact, hEnd⟩
    rcases hEnd with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · obtain ⟨v₁, h₁⟩ :=
        ih a (e j.castSucc).1 v ha (by simpa [collapseEdges] using hr.symm)
      have h₂ : GraphReach e S ((e j.castSucc).1, (r.2, v₁)) ((e j.castSucc).2, (s.2, v₁)) :=
        Relation.ReflTransGen.single
          ⟨j.castSucc, hj,
            by rw [Wreath.act_castSucc]; exact Prod.ext hact rfl, Or.inl ⟨rfl, rfl⟩⟩
      have hqb : q (e j.castSucc).2 = q b := by
        simpa [collapseEdges, q, u, w] using hs.symm.trans hb.symm
      obtain ⟨v₂, h₃⟩ := graphReach_eq_collapse_step hLast hqb s.2 v₁
      exact ⟨v₂, h₁.trans (h₂.trans h₃)⟩
    · obtain ⟨v₁, h₁⟩ :=
        ih a (e j.castSucc).2 v ha (by simpa [collapseEdges] using hr.symm)
      have h₂ : GraphReach e S ((e j.castSucc).2, (r.2, v₁)) ((e j.castSucc).1, (s.2, v₁)) :=
        Relation.ReflTransGen.single
          ⟨j.castSucc, hj,
            by rw [Wreath.act_castSucc]; exact Prod.ext hact rfl, Or.inr ⟨rfl, rfl⟩⟩
      have hqb : q (e j.castSucc).1 = q b := by
        simpa [collapseEdges, q, u, w] using hs.symm.trans hb.symm
      obtain ⟨v₂, h₃⟩ := graphReach_eq_collapse_step hLast hqb s.2 v₁
      exact ⟨v₂, h₁.trans (h₂.trans h₃)⟩

private theorem graphReach_of_reach1 :
    ∀ {k : ℕ} {U : Type*} (e : Fin k → U × U) (S : Set (Fin k))
      {a b : U} {g g' : Wreath k},
      GraphReach e Set.univ (a, g) (b, g') → Reach1 S g g' → GraphReach e S (a, g) (b, g')
  | 0, _, _, _, _, _, (), (), hE, _ => by
    cases hE with
    | refl => exact .refl
    | tail _ hstep => rcases hstep with ⟨i, _⟩; exact Fin.elim0 i
  | k + 1, U, e, S, a, b, (y, v), (y', v'), hE, hS => by
    classical
    let e' : Fin k → U × U := e ∘ Fin.castSucc
    let S' : Set (Fin k) := Fin.castSucc ⁻¹' S
    let u := (e (Fin.last k)).1
    let w := (e (Fin.last k)).2
    have hS' : Reach1 S' y y' := reach1_fst hS
    by_cases hLast : Fin.last k ∈ S
    · -- Case 1: `Fin.last k ∈ S`.
      let D : Finset (Wreath k) := Finset.univ.filter (fun z ↦ v z ≠ v' z)
      let H : Set (Wreath k → ZMod 2) := {δ | GraphReach e S (a, (y, 0)) (a, (y, δ))}
      have hH_zero : (0 : Wreath k → ZMod 2) ∈ H := .refl
      have hH_add : ∀ {δ₁ δ₂}, δ₁ ∈ H → δ₂ ∈ H → δ₁ + δ₂ ∈ H := by
        intro δ₁ δ₂ h₁ h₂
        have h₂' := graphReach_shift_snd δ₁ h₂
        simp only [zero_add] at h₂'
        rw [add_comm]
        exact h₁.trans h₂'
      let R' : Setoid (U × Wreath k) :=
        { r := GraphReach e' Set.univ
          iseqv := ⟨fun _ ↦ .refl, fun h ↦ graphReach_symm h,
            fun h₁ h₂ ↦ h₁.trans h₂⟩ }
      let hasWitness (cls : Quotient R') : Prop :=
        ∃ (p : U × Wreath k) (δ : Wreath k → ZMod 2),
          Quotient.mk R' p = cls ∧ Reach1 S' y p.2 ∧ GraphReach e S (a, (y, 0)) (p.1, (p.2, δ))
      let cQuot (cls : Quotient R') : Wreath k → ZMod 2 :=
        if hW : hasWitness cls then (Classical.choose (Classical.choose_spec hW)) else 0
      let c (p : U × Wreath k) : Wreath k → ZMod 2 := cQuot (Quotient.mk R' p)
      have hc_step : ∀ p q : U × Wreath k, GraphStep e' Set.univ p q → c p = c q := by
        intro p q hpq
        change cQuot (Quotient.mk R' p) = cQuot (Quotient.mk R' q)
        exact congrArg cQuot (Quotient.sound (Relation.ReflTransGen.single hpq))
      have hc_modH : ∀ (p : U × Wreath k) (δ : Wreath k → ZMod 2),
          Reach1 S' y p.2 → GraphReach e S (a, (y, 0)) (p.1, (p.2, δ)) →
          δ + c p ∈ H := by
        intro p δ hpS hReach
        have hW : hasWitness (Quotient.mk R' p) := ⟨p, δ, rfl, hpS, hReach⟩
        have hcp : c p = Classical.choose (Classical.choose_spec hW) := by
          simp only [c, cQuot, hW, ↓reduceDIte]
        let p₀ := Classical.choose hW
        let δ₀ := Classical.choose (Classical.choose_spec hW)
        have hSpec : Quotient.mk R' p₀ = Quotient.mk R' p ∧ Reach1 S' y p₀.2 ∧
            GraphReach e S (a, (y, 0)) (p₀.1, (p₀.2, δ₀)) :=
          Classical.choose_spec (Classical.choose_spec hW)
        have hE' : GraphReach e' Set.univ p p₀ := graphReach_symm (Quotient.exact hSpec.1)
        have hS'pp₀ : Reach1 S' p.2 p₀.2 := (reach1_symm hpS).trans hSpec.2.1
        have hReachS' : GraphReach e' S' p p₀ := graphReach_of_reach1 e' S' hE' hS'pp₀
        have hLift : GraphReach e S (p.1, (p.2, 0)) (p₀.1, (p₀.2, 0)) :=
          graphReach_lift_prev 0 hReachS'
        have h1 : GraphReach e S (a, (y, δ)) (p.1, (p.2, 0)) := by
          have := graphReach_shift_snd δ hReach
          simpa [zero_add, fun_zmod2_add_self] using this
        have h2 : GraphReach e S (p₀.1, (p₀.2, 0)) (a, (y, δ₀)) := by
          have := graphReach_shift_snd δ₀ (graphReach_symm hSpec.2.2)
          simpa [zero_add, fun_zmod2_add_self] using this
        have h3 : GraphReach e S (a, (y, δ)) (a, (y, δ₀)) := h1.trans (hLift.trans h2)
        have h4 : GraphReach e S (a, (y, 0)) (a, (y, δ₀ + δ)) := by
          have := graphReach_shift_snd δ h3
          simpa [fun_zmod2_add_self] using this
        rw [hcp, add_comm]
        exact h4
      have hQuotB : GraphReach (collapseEdges e) Set.univ
          (collapseVertex u w a, y) (collapseVertex u w b, y') :=
        graphReach_quot_proj e hE
      have hQuotBS : GraphReach (collapseEdges e) S'
          (collapseVertex u w a, y) (collapseVertex u w b, y') :=
        graphReach_of_reach1 (collapseEdges e) S' hQuotB hS'
      obtain ⟨δ_b, hReachB⟩ := graphReach_lift_quot hLast hQuotBS a b 0 rfl rfl
      have hD_modH : ∀ z ∈ D, singleW z + (c (u, z) + c (w, z)) ∈ H := by
        intro z hz
        have hne : v z ≠ v' z := (Finset.mem_filter.mp hz).2
        have hSz : Reach1 S' y z := reach1_fst_of_snd_ne_at hS hne
        have hQz : GraphReach (collapseEdges e) Set.univ (collapseVertex u w a, y) (u, z) :=
          graphReach_quot_of_snd_ne_at e hE hne
        have hQzS : GraphReach (collapseEdges e) S' (collapseVertex u w a, y) (u, z) :=
          graphReach_of_reach1 (collapseEdges e) S' hQz hSz
        obtain ⟨δ_z, hReachUz⟩ :=
          graphReach_lift_quot hLast hQzS a u 0 rfl (collapseVertex_left u w)
        have hReachWz : GraphReach e S (a, (y, 0)) (w, (z, δ_z + singleW z)) :=
          hReachUz.trans (Relation.ReflTransGen.single
            ⟨Fin.last k, hLast, (Wreath.act_last (z, δ_z)).symm, Or.inl ⟨rfl, rfl⟩⟩)
        have h1 : δ_z + c (u, z) ∈ H := hc_modH (u, z) δ_z hSz hReachUz
        have h2 : (δ_z + singleW z) + c (w, z) ∈ H :=
          hc_modH (w, z) (δ_z + singleW z) hSz hReachWz
        have hSum := hH_add h1 h2
        have hEq : (δ_z + c (u, z)) + ((δ_z + singleW z) + c (w, z)) =
            singleW z + (c (u, z) + c (w, z)) := by
          have hSelf : δ_z + δ_z = 0 := fun_zmod2_add_self δ_z
          calc (δ_z + c (u, z)) + ((δ_z + singleW z) + c (w, z))
              = (δ_z + δ_z) + (singleW z + (c (u, z) + c (w, z))) := by abel
            _ = singleW z + (c (u, z) + c (w, z)) := by rw [hSelf, zero_add]
        rwa [hEq] at hSum
      have hSumD_modH :
          (∑ z ∈ D, singleW z) + ∑ z ∈ D, (c (u, z) + c (w, z)) ∈ H := by
        rw [← Finset.sum_add_distrib]
        refine Finset.induction_on D (fun _ ↦ by simpa using hH_zero)
          (fun z D' hz ih hSub ↦ ?_) hD_modH
        rw [Finset.sum_insert hz]
        exact hH_add (hSub z (Finset.mem_insert_self z D'))
          (ih (fun z' hz' ↦ hSub z' (Finset.mem_insert_of_mem hz')))
      have hA_modH : c (a, y) ∈ H := by
        simpa using hc_modH (a, y) 0 .refl .refl
      have hB_modH : δ_b + c (b, y') ∈ H := hc_modH (b, y') δ_b hS' hReachB
      have hHom : c (a, y) + c (b, y') + ∑ z ∈ D, (c (u, z) + c (w, z)) = 0 :=
        graphReach_homology_diff fun_zmod2_add_self e c hc_step hE
      have hTotal : δ_b + ∑ z ∈ D, singleW z ∈ H := by
        have hComb := hH_add (hH_add hA_modH hB_modH) hSumD_modH
        have hEq : (c (a, y) + (δ_b + c (b, y'))) +
            ((∑ z ∈ D, singleW z) + ∑ z ∈ D, (c (u, z) + c (w, z))) =
            (δ_b + ∑ z ∈ D, singleW z) +
              (c (a, y) + c (b, y') + ∑ z ∈ D, (c (u, z) + c (w, z))) := by abel
        rw [hEq, hHom, add_zero] at hComb
        exact hComb
      have hDiff : ∑ z ∈ D, singleW z = v + v' := by
        have h1 := sum_singleW_diff v v'
        have h2 := congrArg (fun f ↦ v + f) h1
        rwa [← add_assoc, fun_zmod2_add_self, zero_add] at h2
      rw [hDiff] at hTotal
      have hShift1 : GraphReach e S (a, (y, v)) (a, (y, δ_b + v')) := by
        have hS1 := graphReach_shift_snd v hTotal
        have hEq : δ_b + (v + v') + v = δ_b + v' := by
          calc δ_b + (v + v') + v = δ_b + v' + (v + v) := by abel
            _ = δ_b + v' := by rw [fun_zmod2_add_self, add_zero]
        simpa [zero_add, hEq] using hS1
      have hShift2 : GraphReach e S (a, (y, δ_b + v')) (b, (y', v')) := by
        have hS2 := graphReach_shift_snd (δ_b + v') hReachB
        have hEq : δ_b + (δ_b + v') = v' := by
          rw [← add_assoc, fun_zmod2_add_self, zero_add]
        simpa [zero_add, hEq] using hS2
      exact hShift1.trans hShift2
    · -- Case 2: `Fin.last k ∉ S`, so `v = v'`.
      have hvv : v = v' := by
        by_contra hne
        exact hLast (reach1_last_mem_of_snd_ne hS hne)
      subst hvv
      let c : U × Wreath k → ZMod 2 := fun p ↦ if GraphReach e' Set.univ (a, y) p then 1 else 0
      have hc_step : ∀ p q : U × Wreath k, GraphStep e' Set.univ p q → c p = c q := by
        intro p q hpq
        have hiff : GraphReach e' Set.univ (a, y) p ↔ GraphReach e' Set.univ (a, y) q :=
          ⟨fun h ↦ Relation.ReflTransGen.tail h hpq,
            fun h ↦ h.trans (graphReach_symm (Relation.ReflTransGen.single hpq))⟩
        simp [c, hiff]
      have hHom := graphReach_homology_diff zmod2_add_self e c hc_step hE
      have hFilt : Finset.univ.filter (fun z : Wreath k ↦ v z ≠ v z) = ∅ := by simp
      rw [hFilt, Finset.sum_empty, add_zero] at hHom
      have hcA : c (a, y) = 1 := ite_eq_left Relation.ReflTransGen.refl
      rw [hcA] at hHom
      have hcB : c (b, y') = 1 := by
        have := congrArg (fun x : ZMod 2 ↦ 1 + x) hHom
        rwa [← add_assoc, zmod2_add_self, zero_add, add_zero] at this
      have hE' : GraphReach e' Set.univ (a, y) (b, y') := by
        by_contra hNot
        have h0 : c (b, y') = 0 := by simp [c, hNot]
        rw [h0] at hcB
        exact absurd hcB (by decide)
      exact graphReach_lift_prev v (graphReach_of_reach1 e' S' hE' hS')

private theorem graphReach_biInter {U C : Type*} {k : ℕ}
    (e : Fin k → U × U) (label : Fin k → Finset C) (W : Finset C)
    {x y : U × Wreath k} (hUniv : GraphReach e Set.univ x y)
    (hW : ∀ c ∈ W, GraphReach e {i : Fin k | c ∈ label i} x y) :
    GraphReach e {i : Fin k | W ⊆ label i} x y := by
  classical
  have h1 : Reach1 Set.univ x.2 y.2 := graphReach_snd hUniv
  have h2 : ∀ c ∈ W, Reach1 {i : Fin k | c ∈ label i} x.2 y.2 :=
    fun c hc ↦ graphReach_snd (hW c hc)
  have hInter : Reach1 {i : Fin k | ∀ c ∈ W, c ∈ label i} x.2 y.2 :=
    reach1_biInter W (fun c ↦ {i : Fin k | c ∈ label i}) h1 h2
  have hSub : {i : Fin k | ∀ c ∈ W, c ∈ label i} = {i : Fin k | W ⊆ label i} := by
    ext i; rfl
  rw [hSub] at hInter
  exact graphReach_of_reach1 e {i : Fin k | W ⊆ label i} hUniv hInter

/-! ### Finite Dependence Model from a Finite $\mathrm{LFD}$ Type Model -/

private theorem exists_finite_model_of_isLFDTypeModel
    {L : Language.{u, v}} {V : Type w} [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableEq (LFDFormula L V)]
    {ψ : LFDFormula L V} {𝔑 : Finset (Finset (LFDFormula L V))}
    (h𝔑 : IsLFDTypeModel ψ (↑𝔑 : Set (Finset (LFDFormula L V))))
    {Δ₀ : Finset (LFDFormula L V)} (hΔ₀ : Δ₀ ∈ 𝔑) (hψ : ψ ∈ Δ₀) :
    ψ.HasFiniteModel := by
  classical
  let U := ↥𝔑 × Bool
  let ValidTrans (Δ₁ Δ₂ : ↥𝔑) (X : Finset V) : Prop :=
    depClosure Δ₁.1 X = X ∧ depClosure Δ₂.1 X = X ∧ lfdTypeEquiv X Δ₁.1 Δ₂.1
  let EdgeData := { t : ↥𝔑 × ↥𝔑 × Finset V // ValidTrans t.1 t.2.1 t.2.2 } × Bool
  let k : ℕ := Fintype.card EdgeData
  let eEquiv : Fin k ≃ EdgeData := (Fintype.equivFin EdgeData).symm
  let edgeVarSet (i : Fin k) : Finset V := (eEquiv i).1.1.2.2
  let e (i : Fin k) : U × U :=
    (((eEquiv i).1.1.1, (eEquiv i).2), ((eEquiv i).1.1.2.1, !(eEquiv i).2))
  let label (i : Fin k) : Finset (V ⊕ Fin k) :=
    (edgeVarSet i).image Sum.inl ∪ {Sum.inr i}
  have heValid (i : Fin k) :
      ValidTrans (e i).1.1 (e i).2.1 (edgeVarSet i) := (eEquiv i).1.2
  let a₀ : U × Wreath k := ((⟨Δ₀, hΔ₀⟩, false), wreathZero k)
  let A := { x : U × Wreath k // GraphReach e Set.univ a₀ x }
  let τ (x : A) : ↥𝔑 := x.1.1.1
  have hReachUniv (x y : A) : GraphReach e Set.univ x.1 y.1 :=
    (graphReach_symm x.2).trans y.2
  let equivV (v : V) (x y : A) : Prop :=
    GraphReach e {i : Fin k | Sum.inl v ∈ label i} x.1 y.1
  let hEquivV_setoid (v : V) : Setoid A :=
    { r := equivV v
      iseqv := ⟨fun _ ↦ .refl, fun h ↦ graphReach_symm h,
        fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  let M_fin := Σ v : V, Quotient (hEquivV_setoid v)
  have hNeM : Nonempty M_fin := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨⟨v₀, Quotient.mk (hEquivV_setoid v₀) ⟨a₀, .refl⟩⟩⟩
  have hFinM : Finite M_fin := inferInstance
  let assign (x : A) (v : V) : M_fin := ⟨v, Quotient.mk (hEquivV_setoid v) x⟩
  have hAssign_var_eq {x y : A} {u v : V} (h : assign x u = assign y v) : u = v :=
    congrArg Sigma.fst h
  have hAssign_eq_iff {x y : A} {v : V} : assign x v = assign y v ↔ equivV v x y := by
    constructor
    · intro h
      have hq : Quotient.mk (hEquivV_setoid v) x = Quotient.mk (hEquivV_setoid v) y :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact Quotient.exact hq
    · intro h
      exact congrArg (Sigma.mk v) (Quotient.sound h)
  have hMem_agreeSet {x y : A} {v : V} :
      v ∈ agreeSet (assign x) (assign y) ↔ equivV v x y := by
    rw [mem_agreeSet, hAssign_eq_iff]
  have hAgreePath : ∀ x y : A,
      GraphReach e {i : Fin k | agreeSet (assign x) (assign y) ⊆ edgeVarSet i} x.1 y.1 := by
    intro x y
    let W := agreeSet (assign x) (assign y)
    have hW : ∀ c ∈ W.image Sum.inl, GraphReach e {i : Fin k | c ∈ label i} x.1 y.1 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
      exact hMem_agreeSet.mp hv
    have hInter := graphReach_biInter e label (W.image Sum.inl) (hReachUniv x y) hW
    refine graphReach_mono (fun i hi ↦ ?_) hInter
    intro v hv
    have hmem : Sum.inl v ∈ label i := hi (Finset.mem_image_of_mem Sum.inl hv)
    simp only [label, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Sum.inl.injEq, reduceCtorEq, or_false] at hmem
    rcases hmem with ⟨v', hv', rfl⟩
    exact hv'
  have hP1 : ∀ x y : A, lfdTypeEquiv (agreeSet (assign x) (assign y)) (τ x).1 (τ y).1 := by
    intro x y
    let W := agreeSet (assign x) (assign y)
    suffices ∀ p q : U × Wreath k,
        GraphReach e {i : Fin k | W ⊆ edgeVarSet i} p q → lfdTypeEquiv W p.1.1.1 q.1.1.1 from
      this x.1 y.1 (hAgreePath x y)
    intro p q hpq
    induction hpq with
    | refl => exact lfdTypeEquiv_refl W _
    | @tail r s _ hrs ih =>
      rcases hrs with ⟨i, hi, _, hEnd⟩
      have hVi := heValid i
      rcases hEnd with ⟨hr, hs⟩ | ⟨hr, hs⟩
      · have hStep : lfdTypeEquiv W r.1.1.1 s.1.1.1 := by
          rw [hr, hs]
          exact hVi.2.2.mono hi
        exact ih.trans hStep
      · have hStep : lfdTypeEquiv W r.1.1.1 s.1.1.1 := by
          rw [hr, hs]
          exact hVi.2.2.symm.mono hi
        exact ih.trans hStep
  have hP2 : ∀ x y : A,
      depClosure (τ x).1 (agreeSet (assign x) (assign y)) = agreeSet (assign x) (assign y) := by
    intro x y
    let W := agreeSet (assign x) (assign y)
    refine Finset.Subset.antisymm ?_ ((h𝔑.is_type (τ x).1 (τ x).2).subset_depClosure W)
    intro u hu
    rw [hMem_agreeSet]
    suffices ∀ p q : U × Wreath k,
        GraphReach e {i : Fin k | W ⊆ edgeVarSet i} p q →
        depClosure p.1.1.1 W = depClosure q.1.1.1 W ∧
        (u ∈ depClosure p.1.1.1 W → GraphReach e {i : Fin k | Sum.inl u ∈ label i} p q) from
      (this x.1 y.1 (hAgreePath x y)).2 hu
    intro p q hpq
    induction hpq with
    | refl => exact ⟨rfl, fun _ ↦ .refl⟩
    | @tail r s _ hrs ih =>
      rcases hrs with ⟨i, hi, hact, hEnd⟩
      have hVi := heValid i
      have hType1 : IsLFDType ψ (e i).1.1.1 := h𝔑.is_type (e i).1.1.1 (e i).1.1.2
      have hType2 : IsLFDType ψ (e i).2.1.1 := h𝔑.is_type (e i).2.1.1 (e i).2.1.2
      have hSub1 : depClosure (e i).1.1.1 W ⊆ edgeVarSet i := by
        rw [← hVi.1]; exact hType1.depClosure_mono hi
      have hEq12 : depClosure (e i).1.1.1 W = depClosure (e i).2.1.1 W :=
        depClosure_eq_of_lfdTypeEquiv_of_depClosure_eq hType1 hType2 hi hSub1 hVi.2.1 hVi.2.2
      rcases hEnd with ⟨hr, hs⟩ | ⟨hr, hs⟩
      · have hDepEq : depClosure r.1.1.1 W = depClosure s.1.1.1 W := by
          rw [hr, hs]; exact hEq12
        refine ⟨ih.1.trans hDepEq, fun hup ↦ ?_⟩
        have hur : u ∈ depClosure r.1.1.1 W := ih.1 ▸ hup
        have huEdge : u ∈ edgeVarSet i := hSub1 (hr ▸ hur)
        have huLab : Sum.inl u ∈ label i :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl huEdge)
        exact Relation.ReflTransGen.tail (ih.2 hup) ⟨i, huLab, hact, Or.inl ⟨hr, hs⟩⟩
      · have hDepEq : depClosure r.1.1.1 W = depClosure s.1.1.1 W := by
          rw [hr, hs]; exact hEq12.symm
        refine ⟨ih.1.trans hDepEq, fun hup ↦ ?_⟩
        have hur : u ∈ depClosure r.1.1.1 W := ih.1 ▸ hup
        have huEdge : u ∈ edgeVarSet i := hSub1 (hEq12.symm ▸ (hr ▸ hur))
        have huLab : Sum.inl u ∈ label i :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl huEdge)
        exact Relation.ReflTransGen.tail (ih.2 hup) ⟨i, huLab, hact, Or.inr ⟨hr, hs⟩⟩
  have hStepEdge : ∀ (x : A) (Δ' : ↥𝔑) (X : Finset V) (hV : ValidTrans (τ x) Δ' X),
      ∃ (y : A) (i : Fin k),
        τ y = Δ' ∧
        edgeVarSet i = X ∧
        y.1.1.2 = !x.1.1.2 ∧
        GraphStep e {j : Fin k | j = i} x.1 y.1 := by
    intro x Δ' X hV
    let bit := x.1.1.2
    let i : Fin k := eEquiv.symm (⟨(τ x, Δ', X), hV⟩, bit)
    have hiEquiv : eEquiv i = (⟨(τ x, Δ', X), hV⟩, bit) := eEquiv.apply_symm_apply _
    have he1 : (e i).1 = x.1.1 := by
      ext
      · simp [e, hiEquiv, τ]
      · simp [e, hiEquiv, bit]
    have he2 : (e i).2 = (Δ', !bit) := by simp [e, hiEquiv]
    let y₁ : U × Wreath k := ((Δ', !bit), Wreath.act i x.1.2)
    have hStep : GraphStep e {j : Fin k | j = i} x.1 y₁ :=
      ⟨i, rfl, rfl, Or.inl ⟨he1.symm, he2.symm⟩⟩
    have hyReach : GraphReach e Set.univ a₀ y₁ :=
      Relation.ReflTransGen.tail x.2 (by
        rcases hStep with ⟨j, _, h1, h2⟩
        exact ⟨j, trivial, h1, h2⟩)
    exact ⟨⟨y₁, hyReach⟩, i, rfl, by simp [edgeVarSet, hiEquiv], rfl, hStep⟩
  let instM : L.Structure M_fin :=
    { funMap := fun _ _ ↦ Classical.choice hNeM
      RelMap := fun {n} R d ↦
        ∃ (x : A) (ts : Fin n → V), assign x ∘ ts = d ∧ LFDFormula.rel R ts ∈ (τ x).1 }
  let 𝕄 : @DepModel L V M_fin instM :=
    { admissible := Set.range assign
      admissible_nonempty := ⟨assign ⟨a₀, .refl⟩, ⟨a₀, .refl⟩, rfl⟩ }
  have hTruth : ∀ (φ : LFDFormula L V) (hφ : φ ∈ ψ.closure) (x : A),
      @LFDFormula.Realize L V M_fin instM 𝕄 (assign x) φ ↔ φ ∈ (τ x).1 := by
    intro φ
    induction φ with
    | top =>
      intro _ x
      simp [LFDFormula.realize_top, (h𝔑.is_type (τ x).1 (τ x).2).top_mem]
    | rel R ts =>
      intro _ x
      change (∃ (y : A) (ts' : Fin _ → V), assign y ∘ ts' = assign x ∘ ts ∧
        LFDFormula.rel R ts' ∈ (τ y).1) ↔ LFDFormula.rel R ts ∈ (τ x).1
      constructor
      · rintro ⟨y, ts', hEq, hMem⟩
        have hts : ts' = ts := funext fun i ↦ hAssign_var_eq (congrFun hEq i)
        subst ts'
        have hFV : (LFDFormula.rel R ts : LFDFormula L V).freeVars ⊆
            agreeSet (assign x) (assign y) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          exact mem_agreeSet.mpr (congrFun hEq i).symm
        exact (hP1 x y (LFDFormula.rel R ts) hFV).mpr hMem
      · exact fun hMem ↦ ⟨x, ts, rfl, hMem⟩
    | dep X u =>
      intro _ x
      simp only [LFDFormula.realize_dep]
      constructor
      · intro hReal
        by_contra hNotMem
        have hType : IsLFDType ψ (τ x).1 := h𝔑.is_type (τ x).1 (τ x).2
        let Y : Finset V := depClosure (τ x).1 X
        have huNotY : u ∉ Y := fun hu ↦ hNotMem (mem_depClosure.mp hu)
        have hV : ValidTrans (τ x) (τ x) Y :=
          ⟨hType.depClosure_idem X, hType.depClosure_idem X, lfdTypeEquiv_refl Y _⟩
        obtain ⟨y, i, _, hVarI, hBitNe, hStep⟩ := hStepEdge x (τ x) Y hV
        have hAgreeX : AgreeOn X (assign x) (assign y) := by
          intro v hv
          rw [hAssign_eq_iff]
          have hvY : v ∈ edgeVarSet i := hVarI.symm ▸ hType.subset_depClosure X hv
          have hvLab : Sum.inl v ∈ label i :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hvY)
          rcases hStep with ⟨j, hj, h1, h2⟩
          rw [Set.mem_singleton_iff.mp hj] at h1 h2
          exact Relation.ReflTransGen.single ⟨i, hvLab, h1, h2⟩
        have hEqU : assign x u = assign y u := hReal (assign y) ⟨y, rfl⟩ hAgreeX
        have hEquivU : GraphReach e {j : Fin k | Sum.inl u ∈ label j} x.1 y.1 :=
          hAssign_eq_iff.mp hEqU
        have hTagI : GraphReach e {j : Fin k | Sum.inr i ∈ label j} x.1 y.1 := by
          rcases hStep with ⟨j, hj, h1, h2⟩
          rw [Set.mem_singleton_iff.mp hj] at h1 h2
          exact Relation.ReflTransGen.single
            ⟨i, Finset.mem_union_right _ (Finset.mem_singleton_self _), h1, h2⟩
        have hW : ∀ c ∈ ({Sum.inl u, Sum.inr i} : Finset (V ⊕ Fin k)),
            GraphReach e {j : Fin k | c ∈ label j} x.1 y.1 := by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact hEquivU
          · rw [Finset.mem_singleton.mp hc']; exact hTagI
        have hEmpty := graphReach_biInter e label {Sum.inl u, Sum.inr i} (hReachUniv x y) hW
        have hEqXY : x.1 = y.1 := by
          suffices ∀ p q : U × Wreath k,
              GraphReach e {j : Fin k | {Sum.inl u, Sum.inr i} ⊆ label j} p q → p = q from
            this x.1 y.1 hEmpty
          intro p q hReach
          cases hReach with
          | refl => rfl
          | tail _ hBad =>
            rcases hBad with ⟨j, hj, _, _⟩
            have h1 : Sum.inr i ∈ label j := hj (by simp)
            have h2 : Sum.inl u ∈ label j := hj (by simp)
            simp only [label, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
              reduceCtorEq, Sum.inr.injEq] at h1
            rcases h1 with ⟨_, _, hFalse⟩ | rfl
            · exact absurd hFalse (by simp)
            · simp only [label, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
                Sum.inl.injEq, reduceCtorEq, or_false] at h2
              rcases h2 with ⟨u', hu', rfl⟩
              exact False.elim (huNotY (hVarI ▸ hu'))
        have hBitEq : x.1.1.2 = y.1.1.2 := congrArg (fun p ↦ p.1.2) hEqXY
        rw [hBitNe] at hBitEq
        cases hx : x.1.1.2 <;> simp [hx] at hBitEq
      · rintro hMem _ ⟨y, rfl⟩ hAgreeX
        have hType : IsLFDType ψ (τ x).1 := h𝔑.is_type (τ x).1 (τ x).2
        have huW : u ∈ depClosure (τ x).1 (agreeSet (assign x) (assign y)) :=
          hType.depClosure_mono (subset_agreeSet_iff.mpr hAgreeX) (mem_depClosure.mpr hMem)
        rw [hP2 x y] at huW
        exact mem_agreeSet.mp huW
    | not χ ih =>
      intro hφ x
      rw [LFDFormula.realize_not, ih (LFDFormula.of_not_mem_closure hφ) x,
        (h𝔑.is_type (τ x).1 (τ x).2).not_mem_iff hφ]
    | and χ₁ χ₂ ih₁ ih₂ =>
      intro hφ x
      rw [LFDFormula.realize_and, ih₁ (LFDFormula.and_left_mem_closure hφ) x,
        ih₂ (LFDFormula.and_right_mem_closure hφ) x,
        (h𝔑.is_type (τ x).1 (τ x).2).and_mem_iff hφ]
    | existsDep X χ ih =>
      intro hφ x
      have hχ : χ ∈ ψ.closure := LFDFormula.existsDep_body_mem_closure hφ
      simp only [LFDFormula.realize_existsDep]
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, hAgreeX, hReal'⟩
        have hExMem' : LFDFormula.existsDep X χ ∈ (τ y).1 :=
          (h𝔑.is_type (τ y).1 (τ y).2).existsDep_mem_of_mem hφ ((ih hχ y).mp hReal')
        have hFV : (LFDFormula.existsDep X χ).freeVars ⊆ agreeSet (assign x) (assign y) := by
          rw [LFDFormula.freeVars_existsDep, subset_agreeSet_iff]; exact hAgreeX
        exact (hP1 x y (.existsDep X χ) hFV).mpr hExMem'
      · intro hExMem
        have hType : IsLFDType ψ (τ x).1 := h𝔑.is_type (τ x).1 (τ x).2
        obtain ⟨Δ', hΔ', hχMem', hDepEq, hEquiv⟩ :=
          h𝔑.witness (τ x).1 (τ x).2 X χ hExMem
        let Y : Finset V := depClosure (τ x).1 X
        have hY2 : depClosure Δ' Y = Y := by
          dsimp [Y]; rw [← hDepEq, (h𝔑.is_type Δ' hΔ').depClosure_idem X]
        have hV : ValidTrans (τ x) ⟨Δ', hΔ'⟩ Y := ⟨hType.depClosure_idem X, hY2, hEquiv⟩
        obtain ⟨y, i, hτy, hVarI, _, hStep⟩ := hStepEdge x ⟨Δ', hΔ'⟩ Y hV
        have hAgreeX : AgreeOn X (assign x) (assign y) := by
          intro v hv
          rw [hAssign_eq_iff]
          have hvY : v ∈ edgeVarSet i := hVarI.symm ▸ hType.subset_depClosure X hv
          have hvLab : Sum.inl v ∈ label i :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hvY)
          rcases hStep with ⟨j, hj, h1, h2⟩
          rw [Set.mem_singleton_iff.mp hj] at h1 h2
          exact Relation.ReflTransGen.single ⟨i, hvLab, h1, h2⟩
        refine ⟨assign y, ⟨y, rfl⟩, hAgreeX, (ih hχ y).mpr ?_⟩
        simpa [hτy] using hχMem'
  have hRealψ : @LFDFormula.Realize L V M_fin instM 𝕄 (assign ⟨a₀, .refl⟩) ψ :=
    (hTruth ψ ψ.self_mem_closure ⟨a₀, .refl⟩).mpr hψ
  exact @LFDFormula.hasFiniteModel_of_finite L V M_fin instM hFinM hNeM 𝕄
    (assign ⟨a₀, .refl⟩) ⟨⟨a₀, .refl⟩, rfl⟩ ψ hRealψ

end PrivateWreathCover

public section

/-! ### Unconditional Base Cases and Sharpness Under Standard Lean Axioms -/

/-- **Unconditional Finite Model Property for Empty Variable Type**: when $V$ is empty, every
satisfiable $\mathrm{LFD}$ formula over $(L, V)$ has a one-element finite model on `Fin 1` (proved
under standard Lean axioms). -/
theorem LFDFormula.hasFiniteModelProperty_of_isEmpty
    (L : Language.{u, v}) (V : Type w) [IsEmpty V] :
    LFDFormula.HasFiniteModelProperty L V := by
  intro ψ ⟨M, instM, 𝕄, s, _, hReal⟩
  let _ : L.Structure M := instM
  let inst1 : L.Structure (Fin 1) :=
    { funMap := fun _ _ ↦ 0
      RelMap := fun {k} R _ ↦
        match k, R with
        | 0, R => @Structure.RelMap L M instM 0 R Fin.elim0
        | _ + 1, _ => False }
  let 𝕄₁ : @DepModel L V (Fin 1) inst1 := @DepModel.ofStructure L V (Fin 1) inst1 _
  have hEquiv : ∀ (φ : LFDFormula L V) (t : V → M) (t' : V → Fin 1),
      @LFDFormula.Realize L V (Fin 1) inst1 𝕄₁ t' φ ↔
        @LFDFormula.Realize L V M instM 𝕄 t φ := by
    intro φ
    induction φ with
    | top => intro _ _; exact Iff.rfl
    | @rel k R ts =>
      intro t t'
      cases k with
      | zero =>
        change @Structure.RelMap L (Fin 1) inst1 0 R (t' ∘ ts) ↔
          @Structure.RelMap L M instM 0 R (t ∘ ts)
        have hcomp : t ∘ ts = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        rw [hcomp]
        exact Iff.rfl
      | succ _ => exact isEmptyElim (ts 0)
    | dep X y => intro _ _; exact isEmptyElim y
    | not φ ih => intro t t'; exact not_congr (ih t t')
    | and φ ψ ihφ ihψ => intro t t'; exact and_congr (ihφ t t') (ihψ t t')
    | existsDep X φ ih =>
      intro t t'
      simp only [LFDFormula.realize_existsDep]
      constructor
      · rintro ⟨u', _, _, hφ'⟩
        obtain ⟨u, hu⟩ := 𝕄.admissible_nonempty
        exact ⟨u, hu, fun v _ ↦ isEmptyElim v, (ih u u').mp hφ'⟩
      · rintro ⟨u, _, _, hφ⟩
        refine ⟨t', @DepModel.mem_admissible_ofStructure L V (Fin 1) inst1 _ t',
          agreeOn_refl X t', (ih u t').mpr hφ⟩
  let s₁ : V → Fin 1 := isEmptyElim
  refine ⟨1, inferInstance, inst1, 𝕄₁, s₁,
    @DepModel.mem_admissible_ofStructure L V (Fin 1) inst1 _ s₁, ?_⟩
  exact (hEquiv ψ s s₁).mpr hReal

/-! ### Finite Model Property for $\mathrm{LFD}$ (`Koudijs 2021`) -/

/-- **Finite Model Property for $\mathrm{LFD}$**: every satisfiable $\mathrm{LFD}$ formula over a
first-order language $L$ and finite variable type $V$ admits a finite dependence model.

Raoul Koudijs, *Finite Model Property and Bisimulation for LFD*, Proceedings of the 12th
International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2021),
*Electronic Proceedings in Theoretical Computer Science* (EPTCS), Vol. 346 (2021), pp. 166–178,
`doi:10.4204/eptcs.346.11`. -/
theorem LFDFormula.lfd_hasFiniteModelProperty
    (L : Language.{u, v}) (V : Type w) [Finite V] :
    LFDFormula.HasFiniteModelProperty L V := by
  intro ψ hSat
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · exact LFDFormula.hasFiniteModelProperty_of_isEmpty L V ψ hSat
  · classical
    cases nonempty_fintype V
    obtain ⟨𝔑, _, h𝔑, Δ₀, hΔ₀, hψ⟩ :=
      (LFDFormula.isSatisfiable_iff_exists_finset_isLFDTypeModel ψ).mp hSat
    exact exists_finite_model_of_isLFDTypeModel h𝔑 hΔ₀ hψ

/-! ### Corollaries for $\mathrm{GF}$ and Distinguished $\mathrm{LFD}$ Models -/

/-- **Finite Model Property for the Guarded Fragment**: every satisfiable well-guarded
$\mathrm{GF}$ formula $\varphi$ over a language $L$ and variable type `Var` has a finite
standard $L$-model. -/
theorem GFFormula.gf_hasFiniteModelProperty
    {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    {φ : GFFormula L Var} (hWG : φ.WellGuarded) (hSat : φ.IsSatisfiable) :
    φ.HasFiniteModel :=
  GFFormula.exists_finite_model_of_lfd_fmp hWG
    (LFDFormula.lfd_hasFiniteModelProperty L _) hSat

/-- Any well-guarded $\mathrm{GF}$ formula realized in a nonempty $L$-structure $M$ in any universe
$z$ has a finite standard $L$-model on `Fin n` for some $n \ge 1$. -/
theorem GFFormula.gf_hasFiniteModel_of_realize
    {L : Language.{u, v}} {Var : Type w'} [DecidableEq Var]
    {M : Type z} [L.Structure M] [Nonempty M]
    {φ : GFFormula L Var} (hWG : φ.WellGuarded)
    {g : Var → M} (hReal : φ.Realize g) :
    φ.HasFiniteModel :=
  GFFormula.hasFiniteModel_of_realize_of_lfd_fmp hWG
    (LFDFormula.lfd_hasFiniteModelProperty L _) hReal

/-- Every satisfiable $\mathrm{LFD}$ formula over a finite nonempty variable type $V$ is satisfied
in a finite *distinguished* dependence model over `Fin n` for some $n \ge 1$. -/
theorem LFDFormula.exists_finite_distinguished_model_of_fmp
    {L : Language.{u, v}} {V : Type w} [Finite V] [Nonempty V]
    (ψ : LFDFormula L V) (hSat : ψ.IsSatisfiable) :
    ∃ (n : ℕ) (_ : NeZero n) (inst : L.Structure (Fin n))
      (𝕄 : @DepModel L V (Fin n) inst) (s : V → Fin n),
      𝕄.IsDistinguished ∧ s ∈ 𝕄.admissible ∧
        @LFDFormula.Realize L V (Fin n) inst 𝕄 s ψ :=
  (LFDFormula.lfd_hasFiniteModelProperty L V).exists_finite_distinguished_model ψ hSat

/-- **Nontrivial Dependence Finite-Model Witness**: over any language $L$ with a binary relation
symbol $R \in L.\mathrm{Relations}\ 2$, there exists an $\mathrm{LFD}$ formula containing a
dependence atom ($D_{\{0\}} 1$) that is not dependence-free yet admits a finite dependence model on
`Fin 2` (proved under standard Lean axioms). -/
theorem LFDFormula.exists_dep_finite_model_witness
    {L : Language.{u, v}} (R : L.Relations 2) :
    ∃ ψ : LFDFormula L (Fin 2), ¬ ψ.IsDepFree ∧ ψ.HasFiniteModel := by
  let ψ : LFDFormula L (Fin 2) := .and (.rel R id) (.dep {0} 1)
  refine ⟨ψ, fun h ↦ h.2, ?_⟩
  let inst2 : L.Structure (Fin 2) :=
    { funMap := fun _ _ ↦ 0
      RelMap := fun {k} _ d ↦ match k with | 2 => d 0 ≠ d 1 | _ => False }
  let swap : Fin 2 → Fin 2 := fun i ↦ 1 - i
  let 𝕄₂ : @DepModel L (Fin 2) (Fin 2) inst2 :=
    { admissible := {id, swap}
      admissible_nonempty := ⟨id, Or.inl rfl⟩ }
  refine ⟨2, inferInstance, inst2, 𝕄₂, id, Or.inl rfl, ?_⟩
  refine ⟨?_, ?_⟩
  · change (0 : Fin 2) ≠ 1
    decide
  · intro s' hs' hAgree
    rcases hs' with rfl | rfl
    · rfl
    · have h0 : (0 : Fin 2) = swap 0 := hAgree 0 (Finset.mem_singleton_self 0)
      exfalso
      revert h0
      decide

/-- **Hypothesis-Sharpness of Guarding for the Finite Model Property**: over any first-order
language $L$ containing a binary relation symbol $R \in L.\mathrm{Relations}\ 2$, there exists an
unguarded first-order sentence satisfiable in an $L$-structure on $\mathbb{N}$ that admits no
finite nonempty model (proved under standard Lean axioms). -/
theorem exists_unguarded_fo_infinite_only_witness
    {L : Language.{u, v}} (R : L.Relations 2) :
    ∃ Φ : L.Sentence,
      (∃ inst : L.Structure ℕ, @Sentence.Realize L ℕ inst Φ) ∧
        ∀ (M : Type z) [L.Structure M] [Finite M] [Nonempty M], ¬ (M ⊨ Φ) :=
  exists_unguarded_fo_infinite_models_only R

end

end FirstOrder.Language
