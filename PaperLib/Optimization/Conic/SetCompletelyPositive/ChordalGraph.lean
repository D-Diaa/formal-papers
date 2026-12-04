module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Optimization.Conic.SetCompletelyPositive.PartialMatrix

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chordal Graphs and Positive Semidefinite Matrix Completion

This module establishes Dirac's simplicial-vertex dichotomy for finite chordal simple
graphs, proves the Grone–Johnson–Sá–Wolkowicz (1984) positive semidefinite matrix completion
theorem characterizing chordal graphs, derives its total-cone set-completely positive corollary,
and provides concrete completion and non-completion benchmarks on path and cycle graphs under
standard Lean axioms:

1. **Dirac simplicial dichotomy (`PaperLib.SimpleGraph.IsChordal.exists_simplicial`)**:
   every finite chordal simple graph is either a complete clique or possesses two
   distinct, non-adjacent simplicial vertices.
2. **Grone–Johnson–Sá–Wolkowicz chordal completion theorem**:
   on a finite chordal simple graph `G`, clique positive semidefiniteness is equivalent to global
   positive semidefinite completability
   (`PaperLib.Matrix.PartialSymm.isCliquePsd_iff_exists_psd_agreesWith_of_isChordal`), and across
   all finite simple graphs `G`, chordality is equivalent both to positive semidefinite
   completability of every clique positive semidefinite `G`-partial matrix
   (`PaperLib.SimpleGraph.isChordal_iff_forall_isCliquePsd_completable`) and to total-cone
   set-completely positive completability
   (`PaperLib.SimpleGraph.isChordal_iff_forall_isCliqueSetCP_top_completable`).
3. **Path and cycle completion benchmarks**:
   every finite path graph `SimpleGraph.pathGraph n` is chordal
   (`PaperLib.SimpleGraph.isChordal_pathGraph`) and satisfies positive semidefinite completion
   (`PaperLib.Matrix.PartialSymm.isCliquePsd_iff_exists_psd_agreesWith_pathGraph`), including an
   explicit `pathGraph 3`-partial matrix whose zero-extension fails to be positive semidefinite yet
   admits a positive semidefinite completion
   (`PaperLib.Matrix.PartialSymm.exists_isCliquePsd_not_psd_toSymmFrobenius_pathGraph_three`),
   whereas every cycle `SimpleGraph.cycleGraph m` of length `m ≥ 4` (and in particular
   `cycleGraph 4`) admits an explicit clique positive semidefinite partial matrix with no positive
   semidefinite completion (`PaperLib.SimpleGraph.exists_isCliquePsd_not_completable_cycleGraph`,
   `PaperLib.SimpleGraph.exists_isCliquePsd_not_completable_cycleGraph_four`).

## Main results

- `PaperLib.SimpleGraph.IsChordal.exists_simplicial`.
- `PaperLib.Matrix.PartialSymm.isCliquePsd_iff_exists_psd_agreesWith_of_isChordal`.
- `PaperLib.SimpleGraph.isChordal_iff_forall_isCliquePsd_completable`.
- `PaperLib.SimpleGraph.isChordal_iff_forall_isCliqueSetCP_top_completable`.
- `PaperLib.SimpleGraph.isChordal_pathGraph`,
  `PaperLib.Matrix.PartialSymm.isCliquePsd_iff_exists_psd_agreesWith_pathGraph`,
  `PaperLib.Matrix.PartialSymm.exists_isCliquePsd_not_psd_toSymmFrobenius_pathGraph_three`.
- `PaperLib.SimpleGraph.exists_isCliquePsd_not_completable_cycleGraph`,
  `PaperLib.SimpleGraph.exists_isCliquePsd_not_completable_cycleGraph_four`.

## References

- R. D. Grone, C. R. Johnson, E. M. de Sá, and H. Wolkowicz, *Positive definite completions of
  partial Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124.
  DOI: `10.1016/0024-3795(84)90207-6`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139020411`.
- R. Diestel, *Graph Theory*, 6th ed., Springer, 2025. DOI: `10.1007/978-3-662-70107-2`.
-/

public section

open scoped Matrix

/-! ### Dirac simplicial dichotomy and Grone–Johnson–Sá–Wolkowicz theorem -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- **Dirac's Simplicial Dichotomy**: every finite chordal simple graph is either a clique or
possesses two distinct, non-adjacent simplicial vertices. -/
theorem IsChordal.exists_simplicial {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) :
    G.IsClique (Set.univ : Set V) ∨
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.IsSimplicial u ∧ G.IsSimplicial v := by
  by_cases htop : G = ⊤
  · exact .inl (htop ▸ isClique_univ.mpr rfl)
  · exact .inr (hG.exists_two_not_adj_isSimplicial_of_ne_top htop)

end PaperLib.SimpleGraph

namespace PaperLib.Matrix.PartialSymm

open _root_.Matrix (SymmFrobenius)
open _root_.ProperCone
open PaperLib.Matrix.SymmFrobenius
open PaperLib.Matrix.PosSemidef

private theorem exists_psd_agreesWith_of_isChordal_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsChordal → ∀ M : PartialSymm G, M.IsCliquePsd →
        ∃ X ∈ ProperCone.psdCone V, M.AgreesWith X
  | 0, V, _, G, hn, _, M, _ => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    exact ⟨0, (ProperCone.psdCone V).zero_mem, (agreesWith_iff M 0).mpr fun u ↦ isEmptyElim u⟩
  | k + 1, V, _, G, hn, hG, M, hM => by
    classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hG.exists_isSimplicial
    let V' := ↥({v₀}ᶜ : Set V)
    have hcard' : Fintype.card V' = k := by
      have h1 : Fintype.card V' = Fintype.card V - 1 := by
        simpa [V'] using Fintype.card_compl_set ({v₀} : Set V)
      omega
    obtain ⟨X', hX', hagree'⟩ :=
      exists_psd_agreesWith_of_isChordal_aux k (G.induce ({v₀}ᶜ : Set V)) hcard'
        (hG.induce _) (M.induce ({v₀}ᶜ : Set V)) (hM.induce _)
    rw [agreesWith_iff] at hagree'
    let C := {u : V' // G.Adj v₀ u.1}
    let R := {u : V' // ¬ G.Adj v₀ u.1}
    let eV' : C ⊕ R ≃ V' := Equiv.sumCompl (fun u : V' ↦ G.Adj v₀ u.1)
    have hev_inl : ∀ c : C, eV' (.inl c) = c.1 := fun _ ↦ rfl
    have hev_inr : ∀ r : R, eV' (.inr r) = r.1 := fun _ ↦ rfl
    let eV : Unit ⊕ C ⊕ R ≃ V :=
      { toFun := Sum.elim (fun _ ↦ v₀) (fun x ↦ (eV' x).1)
        invFun := fun v ↦ if hv : v = v₀ then .inl () else .inr (eV'.symm ⟨v, hv⟩)
        left_inv := by
          rintro (⟨⟨⟩⟩ | (c | r))
          · change (if hv : v₀ = v₀ then Sum.inl () else _) = Sum.inl (); simp
          · change (if hv : c.1.1 = v₀ then Sum.inl () else Sum.inr (eV'.symm ⟨c.1.1, hv⟩)) =
              Sum.inr (Sum.inl c)
            split_ifs with hv
            · exact False.elim (c.1.2 hv)
            · have hsub : (⟨c.1.1, hv⟩ : V') = eV' (.inl c) := Subtype.ext rfl
              rw [hsub, eV'.symm_apply_apply]
          · change (if hv : r.1.1 = v₀ then Sum.inl () else Sum.inr (eV'.symm ⟨r.1.1, hv⟩)) =
              Sum.inr (Sum.inr r)
            split_ifs with hv
            · exact False.elim (r.1.2 hv)
            · have hsub : (⟨r.1.1, hv⟩ : V') = eV' (.inr r) := Subtype.ext rfl
              rw [hsub, eV'.symm_apply_apply]
        right_inv := fun v ↦ by by_cases hv : v = v₀ <;> simp [hv] }
    let f₁₂ : Unit ⊕ C → V := Sum.elim (fun _ ↦ v₀) (fun c ↦ c.1.1)
    let K₀ : Finset V := insert v₀ (Finset.univ.image fun c : C ↦ c.1.1)
    have hK₀ : G.IsClique (K₀ : Set V) := by
      rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        _root_.SimpleGraph.isClique_insert]
      exact ⟨by rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne; exact hv₀ c₁.2 c₂.2 hne,
        by rintro _ ⟨c, rfl⟩ _; exact c.2⟩
    obtain ⟨Y₁₂, hY₁₂, hagree₁₂⟩ := (isCliquePsd_iff M).mp hM K₀ hK₀
    have hf₁₂_mem : ∀ x : Unit ⊕ C, f₁₂ x ∈ K₀ := by
      rintro (⟨⟨⟩⟩ | c)
      · exact Finset.mem_insert_self v₀ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    let A₁₂ : SymmFrobenius (Unit ⊕ C) :=
      SymmFrobenius.ofIsSymm (Y₁₂.toMatrix.submatrix f₁₂ f₁₂)
        (by ext x y; exact Y₁₂.toMatrix_apply_comm (f₁₂ y) (f₁₂ x))
    let A₂₃ : SymmFrobenius (C ⊕ R) :=
      SymmFrobenius.ofIsSymm (X'.toMatrix.submatrix eV' eV')
        (by ext x y; exact X'.toMatrix_apply_comm (eV' y) (eV' x))
    have hagree_blocks : ∀ c₁ c₂ : C,
        A₁₂.toMatrix (.inr c₁) (.inr c₂) = A₂₃.toMatrix (.inl c₁) (.inl c₂) := by
      intro c₁ c₂
      change Y₁₂.toMatrix (f₁₂ (.inr c₁)) (f₁₂ (.inr c₂)) =
        X'.toMatrix (eV' (.inl c₁)) (eV' (.inl c₂))
      rw [hagree₁₂ (f₁₂ (.inr c₁)) (hf₁₂_mem (.inr c₁)) (f₁₂ (.inr c₂)) (hf₁₂_mem (.inr c₂)),
        hev_inl c₁, hev_inl c₂]
      symm
      refine (hagree' c₁.1 c₂.1 ?_).trans (induce_entry M _ c₁.1 c₂.1)
      rcases eq_or_ne c₁.1 c₂.1 with hcc | hcc <;>
        [exact .inl hcc; exact .inr (hv₀ c₁.2 c₂.2 (Subtype.coe_ne_coe.mpr hcc))]
    obtain ⟨z, hz_psd⟩ := exists_oneStepCompletion
      ((ProperCone.mem_psdCone_iff.mp hY₁₂).submatrix f₁₂)
      ((ProperCone.mem_psdCone_iff.mp hX').submatrix eV') hagree_blocks
    let W := oneStepCompletion A₁₂ A₂₃ z
    let X : SymmFrobenius V :=
      SymmFrobenius.ofIsSymm (W.toMatrix.submatrix eV.symm eV.symm)
        (by ext u v; exact W.toMatrix_apply_comm (eV.symm v) (eV.symm u))
    refine ⟨X, ProperCone.mem_psdCone_iff.mpr (hz_psd.submatrix eV.symm),
      (agreesWith_iff M X).mpr fun u v huv ↦ ?_⟩
    change W.toMatrix (eV.symm u) (eV.symm v) = M.entry u v
    have h12_00 : W.toMatrix (.inl ()) (.inl ()) = M.entry (f₁₂ (.inl ())) (f₁₂ (.inl ())) := by
      rw [toMatrix_oneStepCompletion_inl_inl]; exact hagree₁₂ _ (hf₁₂_mem _) _ (hf₁₂_mem _)
    have h12_0c : ∀ c : C,
        W.toMatrix (.inl ()) (.inr (.inl c)) = M.entry (f₁₂ (.inl ())) (f₁₂ (.inr c)) :=
      fun c ↦ by
        rw [toMatrix_oneStepCompletion_inl_inr_inl]; exact hagree₁₂ _ (hf₁₂_mem _) _ (hf₁₂_mem _)
    have h12_c0 : ∀ c : C,
        W.toMatrix (.inr (.inl c)) (.inl ()) = M.entry (f₁₂ (.inr c)) (f₁₂ (.inl ())) :=
      fun c ↦ by
        rw [toMatrix_oneStepCompletion_inr_inl_inl]; exact hagree₁₂ _ (hf₁₂_mem _) _ (hf₁₂_mem _)
    have h23 : ∀ x y : C ⊕ R,
        (eV' x).1 = (eV' y).1 ∨ G.Adj (eV' x).1 (eV' y).1 →
          W.toMatrix (.inr x) (.inr y) = M.entry (eV' x).1 (eV' y).1 := by
      intro x y hxy
      rw [toMatrix_oneStepCompletion_inr_inr]
      change X'.toMatrix (eV' x) (eV' y) = M.entry (eV' x).1 (eV' y).1
      exact (hagree' (eV' x) (eV' y) (hxy.imp (fun h ↦ Subtype.ext h) id)).trans
        (induce_entry M _ (eV' x) (eV' y))
    have hev_u : eV (eV.symm u) = u := eV.apply_symm_apply u
    have hev_v : eV (eV.symm v) = v := eV.apply_symm_apply v
    rcases hx : eV.symm u with ⟨⟨⟩⟩ | x <;> rcases hy : eV.symm v with ⟨⟨⟩⟩ | y
    · have hu0 : u = f₁₂ (.inl ()) := by rw [← hev_u, hx]; rfl
      have hv0 : v = f₁₂ (.inl ()) := by rw [← hev_v, hy]; rfl
      rw [hu0, hv0]; exact h12_00
    · rcases y with c | r
      · have hu0 : u = f₁₂ (.inl ()) := by rw [← hev_u, hx]; rfl
        have hvc : v = f₁₂ (.inr c) := by
          rw [← hev_v, hy]; exact congrArg Subtype.val (hev_inl c)
        rw [hu0, hvc]; exact h12_0c c
      · have hu0 : u = v₀ := by rw [← hev_u, hx]; rfl
        have hvr : v = r.1.1 := by
          rw [← hev_v, hy]; exact congrArg Subtype.val (hev_inr r)
        rw [hu0, hvr] at huv
        exact huv.elim (fun h ↦ False.elim (r.1.2 h.symm)) (fun h ↦ False.elim (r.2 h))
    · rcases x with c | r
      · have huc : u = f₁₂ (.inr c) := by
          rw [← hev_u, hx]; exact congrArg Subtype.val (hev_inl c)
        have hv0 : v = f₁₂ (.inl ()) := by rw [← hev_v, hy]; rfl
        rw [huc, hv0]; exact h12_c0 c
      · have hur : u = r.1.1 := by
          rw [← hev_u, hx]; exact congrArg Subtype.val (hev_inr r)
        have hv0 : v = v₀ := by rw [← hev_v, hy]; rfl
        rw [hur, hv0] at huv
        exact huv.elim (fun h ↦ False.elim (r.1.2 h)) (fun h ↦ False.elim (r.2 h.symm))
    · have hu' : u = (eV' x).1 := by rw [← hev_u, hx]; rfl
      have hv' : v = (eV' y).1 := by rw [← hev_v, hy]; rfl
      rw [hu', hv'] at huv ⊢; exact h23 x y huv

/-- **Grone–Johnson–Sá–Wolkowicz Theorem (chordal sufficiency)**: on a finite chordal simple graph
`G`, a `G`-partial symmetric matrix admits a positive semidefinite completion in
`ProperCone.psdCone V` if and only if it is clique positive semidefinite. -/
theorem isCliquePsd_iff_exists_psd_agreesWith_of_isChordal
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsChordal) (M : PartialSymm G) :
    M.IsCliquePsd ↔ ∃ X ∈ ProperCone.psdCone V, M.AgreesWith X :=
  ⟨exists_psd_agreesWith_of_isChordal_aux (Fintype.card V) G rfl hG M,
    isCliquePsd_of_exists_psd_agreesWith⟩

end PaperLib.Matrix.PartialSymm

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open _root_.ProperCone
open PaperLib.ProperCone
open PaperLib.Matrix
open PaperLib.Matrix.PartialSymm

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : Fin m) (hx : x.val + 1 < m) :
    (x + 1).val = x.val + 1 := by
  have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hx]

private noncomputable def cyclePartialSymm {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 4 ≤ m) (f : cycleGraph m ↪g G) : PartialSymm G := by
  classical
  let P : V → V → Prop := fun u v ↦
    ∃ i : Fin m, i.val + 1 < m ∧ ((u = f i ∧ v = f (i + 1)) ∨ (u = f (i + 1) ∧ v = f i))
  have hP_symm : ∀ u v, P u v ↔ P v u := fun u v ↦
    exists_congr fun i ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩),
       fun h ↦ h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩)⟩
  refine
    { entry := fun u v ↦ if u = v ∨ P u v then 1 else 0
      symm := fun u v ↦ ite_congr
        (propext (by rw [eq_comm, hP_symm u v])) (fun _ ↦ rfl) (fun _ ↦ rfl)
      zero_of_not_adj := fun u v huv hadj ↦ by
        split_ifs with h
        · rcases h with rfl | ⟨i, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
          · exact False.elim (huv rfl)
          · exact False.elim
              (hadj (f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)))
          · exact False.elim
              (hadj (f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)).symm)
        · rfl }

private lemma cyclePartialSymm_diag {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 4 ≤ m) (f : cycleGraph m ↪g G) (u : V) :
    (cyclePartialSymm hm f).entry u u = 1 := by
  classical
  change (if u = u ∨ _ then (1 : ℝ) else 0) = 1
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (.inl rfl))

private lemma cyclePartialSymm_path_edge {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 4 ≤ m) (f : cycleGraph m ↪g G) {i : Fin m} (hi : i.val + 1 < m) :
    (cyclePartialSymm hm f).entry (f i) (f (i + 1)) = 1 := by
  classical
  change (if f i = f (i + 1) ∨ _ then (1 : ℝ) else 0) = 1
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (.inr ⟨i, hi, .inl ⟨rfl, rfl⟩⟩))

private lemma cyclePartialSymm_closing_edge {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 4 ≤ m) (f : cycleGraph m ↪g G) :
    (cyclePartialSymm hm f).entry (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩) = 0 := by
  classical
  change (if f ⟨0, by omega⟩ = f ⟨m - 1, by omega⟩ ∨ _ then (1 : ℝ) else 0) = 0
  refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
  rcases h with heq | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hval := congrArg Fin.val (f.injective heq); dsimp at hval; omega
  · have hi0 : i = ⟨0, by omega⟩ := (f.injective h1).symm
    have hval := congrArg Fin.val (f.injective h2)
    rw [hi0, fin_add_one_val (by omega) ⟨0, by omega⟩ (by simp; omega)] at hval
    dsimp at hval; omega
  · have him : i = ⟨m - 1, by omega⟩ := (f.injective h2).symm
    rw [him] at hi; dsimp at hi; omega

private lemma edge_ite_mul_eq {α : Type*} [DecidableEq α] {a b u v : α} (hab : a ≠ b)
    (x y : ℝ) :
    x * ((if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then (1 : ℝ) else 0) * y) =
      (if u = a then x else 0) * (if v = b then y else 0) +
        (if u = b then x else 0) * (if v = a then y else 0) := by
  by_cases hua : u = a
  · subst hua
    by_cases hvb : v = b
    · subst hvb; simp [hab]
    · simp [hvb, hab]
  · by_cases hub : u = b
    · subst hub
      by_cases hva : v = a
      · subst hva; simp [hab.symm]
      · simp [hva, hab.symm]
    · simp [hua, hub]

private lemma isCliquePsd_cyclePartialSymm {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} [NeZero m] (hm : 4 ≤ m) (f : cycleGraph m ↪g G) :
    (cyclePartialSymm hm f).IsCliquePsd := by
  classical
  rw [isCliquePsd_iff_forall_submatrix_posSemidef]
  intro K hK
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      ((cyclePartialSymm hm f).toSymmFrobenius.isSymm_toMatrix.submatrix _))
    fun x ↦ ?_
  let IK : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ i.val + 1 < m ∧ f i ∈ K ∧ f (i + 1) ∈ K
  have hIK_sub : ∀ i ∈ IK, ∀ j ∈ IK, i = j := by
    intro i hi j hj
    simp only [IK, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    wlog hij_lt : i.val < j.val generalizing i j
    · exact this j i hj hi (Ne.symm hij) (by omega)
    have hj1_val : (j + 1).val = j.val + 1 := fin_add_one_val (by omega) j hj.1
    have hij1_ne : i ≠ j + 1 := fun h ↦ by have := congrArg Fin.val h; omega
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
        (f.map_adj_iff.mp (hK hi.2.1 hj.2.2 (f.injective.ne hij1_ne))) with h1 | h2
    · exact hij (add_right_cancel h1).symm
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
          (f.map_adj_iff.mp (hK hi.2.1 hj.2.1 (f.injective.ne hij))) with h3 | h4
      · have hval1 := congrArg Fin.val h2
        have hval2 := congrArg Fin.val h3
        rw [fin_add_one_val (by omega) i hi.1] at hval2
        by_cases hj2 : (j + 1).val + 1 < m
        · rw [fin_add_one_val (by omega) (j + 1) hj2] at hval1; omega
        · have hj1_last : j + 1 = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj1_add : (j + 1) + 1 = ⟨0, by omega⟩ := by
            ext
            have h1' : (1 : Fin m).val = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
            rw [hj1_last, Fin.val_add, h1', show m - 1 + 1 = m by omega, Nat.mod_self]
          rw [hj1_add] at hval1; dsimp at hval1; omega
      · have hval := congrArg Fin.val h4; rw [hj1_val] at hval; omega
  have hentry : ∀ u v : K,
      (cyclePartialSymm hm f).entry u.1 v.1 =
        (if u = v then 1 else 0) +
          ∑ i ∈ IK,
            if (u.1 = f i ∧ v.1 = f (i + 1)) ∨ (u.1 = f (i + 1) ∧ v.1 = f i) then 1 else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have hsum0 : ∑ i ∈ IK, (if (u.1 = f i ∧ u.1 = f (i + 1)) ∨
          (u.1 = f (i + 1) ∧ u.1 = f i) then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim ?_
        have hne : f i ≠ f (i + 1) :=
          (f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)).ne
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (h1.symm.trans h2)
        · exact hne (h2.symm.trans h1)
      rw [cyclePartialSymm_diag, hsum0, add_zero, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    · have huv_val : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (huv h), zero_add]
      by_cases hex : ∃ i ∈ IK, (u.1 = f i ∧ v.1 = f (i + 1)) ∨ (u.1 = f (i + 1) ∧ v.1 = f i)
      · obtain ⟨i₀, hi₀, hi₀_eq⟩ := hex
        have hsum1 :
            (∑ i ∈ IK,
              if (u.1 = f i ∧ v.1 = f (i + 1)) ∨ (u.1 = f (i + 1) ∧ v.1 = f i)
                then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single i₀ (fun j hj hji ↦ False.elim (hji (hIK_sub j hj i₀ hi₀)))
            (fun h ↦ False.elim (h hi₀)),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hi₀_eq)]
        rw [hsum1]
        simp only [IK, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        change (if u.1 = v.1 ∨ _ then (1 : ℝ) else 0) = 1
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (.inr ⟨i₀, hi₀.1, hi₀_eq⟩))
      · have hsum0 :
            (∑ i ∈ IK,
              if (u.1 = f i ∧ v.1 = f (i + 1)) ∨ (u.1 = f (i + 1) ∧ v.1 = f i)
                then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hex ⟨i, hi, h⟩)
        rw [hsum0]
        change (if u.1 = v.1 ∨ _ then (1 : ℝ) else 0) = 0
        refine ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim huv_val fun ⟨i, hi_lt, hi_eq⟩ ↦ ?_)
        rcases hi_eq with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
        · exact hex ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hi_lt, hu_eq ▸ u.2, hv_eq ▸ v.2⟩, .inl ⟨hu_eq, hv_eq⟩⟩
        · exact hex ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hi_lt, hv_eq ▸ v.2, hu_eq ▸ u.2⟩, .inr ⟨hu_eq, hv_eq⟩⟩
  let Asub : Matrix K K ℝ :=
    (cyclePartialSymm hm f).toSymmFrobenius.toMatrix.submatrix ((↑) : K → V) ((↑) : K → V)
  have hquad :
      star x ⬝ᵥ Asub *ᵥ x =
        (∑ u : K, x u ^ 2) +
          ∑ i ∈ IK, 2 * (∑ u : K, if u.1 = f i then x u else 0) *
            (∑ v : K, if v.1 = f (i + 1) then x v else 0) := by
    dsimp only [Asub]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.submatrix_apply,
      toMatrix_toSymmFrobenius_apply]
    simp only [hentry, add_mul, mul_add, Finset.sum_add_distrib]
    have hdiag_sum :
        (∑ u : K, x u * ∑ v : K, (if u = v then (1 : ℝ) else 0) * x v) = ∑ u : K, x u ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [hvu.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ u)))]
      have h1 : (if u = u then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
      rw [h1, one_mul, ← sq]
    have hoff_sum :
        (∑ u : K, x u * ∑ v : K,
          (∑ i ∈ IK,
            if (u.1 = f i ∧ v.1 = f (i + 1)) ∨ (u.1 = f (i + 1) ∧ v.1 = f i)
              then (1 : ℝ) else 0) * x v) =
          ∑ i ∈ IK, 2 * (∑ u : K, if u.1 = f i then x u else 0) *
            (∑ v : K, if v.1 = f (i + 1) then x v else 0) := by
      trans ∑ i ∈ IK, ∑ u : K, ∑ v : K,
        x u * ((if (u.1 = f i ∧ v.1 = f (i + 1)) ∨ (u.1 = f (i + 1) ∧ v.1 = f i)
          then (1 : ℝ) else 0) * x v)
      · simp only [Finset.sum_mul, Finset.mul_sum]
        exact (Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm).trans Finset.sum_comm
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : f i ≠ f (i + 1) :=
        (f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)).ne
      have h1 :
          (∑ u : K, ∑ v : K,
            (if u.1 = f i then x u else 0) * (if v.1 = f (i + 1) then x v else 0)) =
            (∑ u : K, if u.1 = f i then x u else 0) *
              (∑ v : K, if v.1 = f (i + 1) then x v else 0) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      have h2 :
          (∑ u : K, ∑ v : K,
            (if u.1 = f (i + 1) then x u else 0) * (if v.1 = f i then x v else 0)) =
            (∑ u : K, if u.1 = f i then x u else 0) *
              (∑ v : K, if v.1 = f (i + 1) then x v else 0) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦
          (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans (Finset.mul_sum _ _ _).symm
      have hsum :
          (∑ u : K, ∑ v : K, x u *
            ((if (u.1 = f i ∧ v.1 = f (i + 1)) ∨ (u.1 = f (i + 1) ∧ v.1 = f i)
              then (1 : ℝ) else 0) * x v)) =
            (∑ u : K, ∑ v : K,
              (if u.1 = f i then x u else 0) * (if v.1 = f (i + 1) then x v else 0)) +
            (∑ u : K, ∑ v : K,
              (if u.1 = f (i + 1) then x u else 0) * (if v.1 = f i then x v else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ edge_ite_mul_eq hne (x u) (x v)
      linarith
    rw [hdiag_sum, hoff_sum]
  change 0 ≤ star x ⬝ᵥ Asub *ᵥ x
  rw [hquad]
  by_cases hIK_empty : IK = ∅
  · rw [hIK_empty, Finset.sum_empty, add_zero]; exact Finset.sum_nonneg fun u _ ↦ sq_nonneg _
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hIK_empty
    rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun j hj ↦ hIK_sub j hj i₀ hi₀⟩,
      Finset.sum_singleton]
    have hi₀' := hi₀
    simp only [IK, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀'
    let u₀ : K := ⟨f i₀, hi₀'.2.1⟩
    let v₀ : K := ⟨f (i₀ + 1), hi₀'.2.2⟩
    have huv₀ : u₀ ≠ v₀ := fun h ↦
      (f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i₀)).ne
        (congrArg Subtype.val h)
    have hsu : (∑ u : K, if u.1 = f i₀ then x u else 0) = x u₀ :=
      Finset.sum_eq_single u₀
        (fun u _ hu ↦ by simp [show u.1 ≠ f i₀ from fun h ↦ hu (Subtype.ext h)])
        (fun h ↦ False.elim (h (Finset.mem_univ u₀))) |>.trans (by simp [u₀])
    have hsv : (∑ v : K, if v.1 = f (i₀ + 1) then x v else 0) = x v₀ :=
      Finset.sum_eq_single v₀
        (fun v _ hv ↦ by simp [show v.1 ≠ f (i₀ + 1) from fun h ↦ hv (Subtype.ext h)])
        (fun h ↦ False.elim (h (Finset.mem_univ v₀))) |>.trans (by simp [v₀])
    rw [hsu, hsv]
    have hu₀_mem : u₀ ∈ Finset.univ.erase v₀ := Finset.mem_erase.mpr ⟨huv₀, Finset.mem_univ _⟩
    have hsplit_K :
        (∑ u : K, x u ^ 2) = x u₀ ^ 2 + x v₀ ^ 2 +
          ∑ u ∈ (Finset.univ.erase v₀).erase u₀, x u ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), ← Finset.add_sum_erase _ _ hu₀_mem]
      ring
    rw [hsplit_K]
    have hsq2 : x u₀ ^ 2 + x v₀ ^ 2 + 2 * x u₀ * x v₀ = (x u₀ + x v₀) ^ 2 := by ring
    linarith [hsq2, sq_nonneg (x u₀ + x v₀),
      Finset.sum_nonneg (s := (Finset.univ.erase v₀).erase u₀) fun u _ ↦ sq_nonneg (x u)]

private lemma quad_sub_single {V : Type*} [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ) (u v : V) :
    star (Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)) ⬝ᵥ
        X *ᵥ (Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ)) =
      X u u - X u v - X v u + X v v := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib, Pi.single_apply]
  have hsingle : ∀ a b : V,
      (∑ x : V, (if x = a then (1 : ℝ) else 0) *
        ∑ y : V, X x y * (if y = b then (1 : ℝ) else 0)) = X a b := fun a b ↦ by
    rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx])
      (fun h ↦ False.elim (h (Finset.mem_univ a)))]
    simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single b (fun y _ hy ↦ by simp [hy])
      (fun h ↦ False.elim (h (Finset.mem_univ b)))]
    simp
  rw [hsingle u u, hsingle u v, hsingle v u, hsingle v v]; ring

private lemma not_exists_psd_agreesWith_cyclePartialSymm {V : Type*} [Fintype V]
    {G : SimpleGraph V} {m : ℕ} [NeZero m] (hm : 4 ≤ m) (f : cycleGraph m ↪g G) :
    ¬ ∃ X ∈ ProperCone.psdCone V, (cyclePartialSymm hm f).AgreesWith X := by
  classical
  rintro ⟨X, hX, hagree⟩
  rw [agreesWith_iff] at hagree
  have hpsd : X.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hX
  have hdiag : ∀ i : Fin m, X.toMatrix (f i) (f i) = 1 := fun i ↦
    (hagree (f i) (f i) (.inl rfl)).trans (cyclePartialSymm_diag hm f (f i))
  have hadj_val : ∀ k : ℕ, (hk : k + 1 < m) →
      X.toMatrix (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) = 1 := by
    intro k hk
    have heq : (⟨k, by omega⟩ : Fin m) + 1 = ⟨k + 1, hk⟩ :=
      Fin.ext (fin_add_one_val (by omega) ⟨k, by omega⟩ hk)
    have hadj : G.Adj (f ⟨k, by omega⟩) (f (⟨k, by omega⟩ + 1)) :=
      f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (m := m) (by omega) ⟨k, by omega⟩)
    rw [← heq]
    exact (hagree (f ⟨k, by omega⟩) (f (⟨k, by omega⟩ + 1)) (.inr hadj)).trans
      (cyclePartialSymm_path_edge hm f hk)
  have hstep : ∀ k : ℕ, (hk : k + 1 < m) →
      X.toMatrix *ᵥ (Pi.single (f ⟨k, by omega⟩) (1 : ℝ) -
        Pi.single (f ⟨k + 1, hk⟩) (1 : ℝ)) = 0 := by
    intro k hk
    rw [← hpsd.dotProduct_mulVec_zero_iff, quad_sub_single, hdiag ⟨k, by omega⟩,
      hdiag ⟨k + 1, hk⟩, hadj_val k hk,
      X.toMatrix_apply_comm (f ⟨k + 1, hk⟩) (f ⟨k, by omega⟩), hadj_val k hk]
    ring
  let dVec : V → ℝ :=
    Pi.single (f ⟨0, by omega⟩) (1 : ℝ) - Pi.single (f ⟨m - 1, by omega⟩) (1 : ℝ)
  have htel : X.toMatrix *ᵥ dVec = 0 := by
    let g : ℕ → V → ℝ := fun k ↦
      if hk : k < m then Pi.single (f ⟨k, hk⟩) (1 : ℝ) else 0
    have hsum :
        (∑ k ∈ Finset.range (m - 1), X.toMatrix *ᵥ (g k - g (k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk1 : k < m := by omega
      have hk2 : k + 1 < m := by omega
      simp only [g, hk1, hk2, ↓reduceDIte]
      exact hstep k hk2
    rw [← Matrix.mulVec_sum, Finset.sum_range_sub' g (m - 1)] at hsum
    have h0 : 0 < m := by omega
    have hm1 : m - 1 < m := by omega
    simpa only [dVec, g, h0, hm1, ↓reduceDIte] using hsum
  have heq0 : (⟨m - 1, by omega⟩ : Fin m) + 1 = ⟨0, by omega⟩ := by
    ext
    have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, h1, show (⟨m - 1, by omega⟩ : Fin m).val = m - 1 from rfl,
      show m - 1 + 1 = m by omega, Nat.mod_self]
  have hadj_close : G.Adj (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩) :=
    f.map_adj_iff.mpr (heq0 ▸ (TauCeti.cycleGraph_adj_add_one (m := m) (by omega)
      ⟨m - 1, by omega⟩).symm)
  have hclose : X.toMatrix (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩) = 0 :=
    (hagree (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩) (.inr hadj_close)).trans
      (cyclePartialSymm_closing_edge hm f)
  have hzero : star dVec ⬝ᵥ X.toMatrix *ᵥ dVec = 0 := by
    rw [htel, dotProduct_zero]
  dsimp only [dVec] at hzero
  rw [quad_sub_single, hdiag ⟨0, by omega⟩, hdiag ⟨m - 1, by omega⟩, hclose,
    X.toMatrix_apply_comm (f ⟨m - 1, by omega⟩) (f ⟨0, by omega⟩), hclose] at hzero
  linarith

/-- **Grone–Johnson–Sá–Wolkowicz (1984) Theorem**: a finite simple graph `G` is chordal if and only
if every clique positive semidefinite `G`-partial symmetric matrix admits a positive semidefinite
completion in `ProperCone.psdCone V`. -/
theorem isChordal_iff_forall_isCliquePsd_completable {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsChordal ↔
      ∀ M : PartialSymm G, M.IsCliquePsd →
        ∃ X ∈ ProperCone.psdCone V, M.AgreesWith X := by
  refine ⟨fun hG M ↦ (M.isCliquePsd_iff_exists_psd_agreesWith_of_isChordal hG).mp, fun h ↦ ?_⟩
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  exact ⟨fun f ↦ @not_exists_psd_agreesWith_cyclePartialSymm V _ G m ⟨by omega⟩ hm f
    (@h (@cyclePartialSymm V G m ⟨by omega⟩ hm f)
      (@isCliquePsd_cyclePartialSymm V _ G m ⟨by omega⟩ hm f))⟩

/-- **Total-Cone Set-Completely Positive Completion Characterization**: a finite simple graph `G`
is chordal if and only if every `G`-partial symmetric matrix that is clique set-completely
positive relative to `⊤ : ProperCone ℝ (EuclideanSpace ℝ V)` admits a global completion in
`PaperLib.ProperCone.setCompletelyPositive (⊤ : ProperCone ℝ (EuclideanSpace ℝ V))`. -/
theorem isChordal_iff_forall_isCliqueSetCP_top_completable
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsChordal ↔
      ∀ M : PartialSymm G,
        M.IsCliqueSetCP (⊤ : ProperCone ℝ (EuclideanSpace ℝ V)) →
          ∃ X ∈ setCompletelyPositive (⊤ : ProperCone ℝ (EuclideanSpace ℝ V)),
            M.AgreesWith X := by
  rw [isChordal_iff_forall_isCliquePsd_completable]
  exact forall_congr' fun M ↦ imp_congr M.isCliqueSetCP_top_iff_isCliquePsd.symm
    M.exists_setCompletelyPositive_top_agreesWith_iff.symm

/-! ### Concrete chordal and non-chordal completion benchmarks -/

/-- Every finite path graph `SimpleGraph.pathGraph n` is chordal. -/
theorem isChordal_pathGraph (n : ℕ) : (pathGraph n).IsChordal :=
  (isAcyclic_pathGraph n).isChordal

end PaperLib.SimpleGraph

namespace PaperLib.Matrix.PartialSymm

open _root_.Matrix (SymmFrobenius)
open _root_.ProperCone
open PaperLib.Matrix.SymmFrobenius

/-- On any finite path graph `SimpleGraph.pathGraph n`, a partial symmetric matrix is clique
positive semidefinite if and only if it admits a positive semidefinite completion. -/
theorem isCliquePsd_iff_exists_psd_agreesWith_pathGraph
    {n : ℕ} (M : PartialSymm (SimpleGraph.pathGraph n)) :
    M.IsCliquePsd ↔ ∃ X ∈ ProperCone.psdCone (Fin n), M.AgreesWith X :=
  M.isCliquePsd_iff_exists_psd_agreesWith_of_isChordal (PaperLib.SimpleGraph.isChordal_pathGraph n)

/-- On `SimpleGraph.pathGraph 3`, there exists a clique positive semidefinite partial symmetric
matrix whose naive zero-extension `M.toSymmFrobenius` is not positive semidefinite, yet which
admits a positive semidefinite completion in `ProperCone.psdCone (Fin 3)`. -/
theorem exists_isCliquePsd_not_psd_toSymmFrobenius_pathGraph_three :
    ∃ M : PartialSymm (SimpleGraph.pathGraph 3),
      M.IsCliquePsd ∧
        M.toSymmFrobenius ∉ ProperCone.psdCone (Fin 3) ∧
          ∃ X ∈ ProperCone.psdCone (Fin 3), M.AgreesWith X := by
  let ones : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let X₀ : SymmFrobenius (Fin 3) := SymmFrobenius.outerSelf ones
  have hX₀ : X₀ ∈ ProperCone.psdCone (Fin 3) := ProperCone.outerSelf_mem_psdCone ones
  have hX₀_apply : ∀ u v : Fin 3, X₀.toMatrix u v = 1 := fun u v ↦ by
    simp [X₀, ones, SymmFrobenius.toMatrix_outerSelf_apply]
  let M : PartialSymm (SimpleGraph.pathGraph 3) :=
    toPartialSymm (SimpleGraph.pathGraph 3) X₀
  have hagree : M.AgreesWith X₀ := (M.agreesWith_iff_toPartialSymm_eq X₀).mpr rfl
  refine ⟨M, M.isCliquePsd_of_exists_psd_agreesWith ⟨X₀, hX₀, hagree⟩, ?_, X₀, hX₀, hagree⟩
  intro hpsd
  let w : Fin 3 → ℝ := ![1, -1, 1]
  have hw := (ProperCone.mem_psdCone_iff.mp hpsd).dotProduct_mulVec_nonneg w
  have hadj01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by rw [SimpleGraph.pathGraph_adj]; decide
  have hadj12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by rw [SimpleGraph.pathGraph_adj]; decide
  have hnadj02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by rw [SimpleGraph.pathGraph_adj]; decide
  have he00 : M.entry 0 0 = 1 :=
    (toPartialSymm_entry_of_eq_or_adj _ X₀ (.inl rfl)).trans (hX₀_apply 0 0)
  have he11 : M.entry 1 1 = 1 :=
    (toPartialSymm_entry_of_eq_or_adj _ X₀ (.inl rfl)).trans (hX₀_apply 1 1)
  have he22 : M.entry 2 2 = 1 :=
    (toPartialSymm_entry_of_eq_or_adj _ X₀ (.inl rfl)).trans (hX₀_apply 2 2)
  have he01 : M.entry 0 1 = 1 :=
    (toPartialSymm_entry_of_eq_or_adj _ X₀ (.inr hadj01)).trans (hX₀_apply 0 1)
  have he10 : M.entry 1 0 = 1 := (M.entry_comm 1 0).trans he01
  have he12 : M.entry 1 2 = 1 :=
    (toPartialSymm_entry_of_eq_or_adj _ X₀ (.inr hadj12)).trans (hX₀_apply 1 2)
  have he21 : M.entry 2 1 = 1 := (M.entry_comm 2 1).trans he12
  have he02 : M.entry 0 2 = 0 :=
    toPartialSymm_entry_of_not_adj _ X₀ (by decide) hnadj02
  have he20 : M.entry 2 0 = 0 := (M.entry_comm 2 0).trans he02
  have hval : star w ⬝ᵥ M.toSymmFrobenius.toMatrix *ᵥ w = -1 := by
    simp only [w, dotProduct, Matrix.mulVec, star_trivial, toMatrix_toSymmFrobenius_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      he00, he11, he22, he01, he10, he12, he21, he02, he20]
    norm_num
  linarith

end PaperLib.Matrix.PartialSymm

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open _root_.ProperCone
open PaperLib.Matrix

/-- Every cycle graph `SimpleGraph.cycleGraph m` of length `m ≥ 4` admits a clique positive
semidefinite partial symmetric matrix with no positive semidefinite completion. -/
theorem exists_isCliquePsd_not_completable_cycleGraph {m : ℕ} (hm : 4 ≤ m) :
    ∃ M : PartialSymm (cycleGraph m),
      M.IsCliquePsd ∧ ¬ ∃ X ∈ ProperCone.psdCone (Fin m), M.AgreesWith X :=
  have : NeZero m := ⟨by omega⟩
  ⟨cyclePartialSymm hm Embedding.refl,
    isCliquePsd_cyclePartialSymm hm Embedding.refl,
    not_exists_psd_agreesWith_cyclePartialSymm hm Embedding.refl⟩

/-- The four-cycle `SimpleGraph.cycleGraph 4` is not chordal and admits a clique positive
semidefinite partial symmetric matrix with no positive semidefinite completion in
`ProperCone.psdCone (Fin 4)`. -/
theorem exists_isCliquePsd_not_completable_cycleGraph_four :
    ¬ (cycleGraph 4).IsChordal ∧
      ∃ M : PartialSymm (cycleGraph 4),
        M.IsCliquePsd ∧ ¬ ∃ X ∈ ProperCone.psdCone (Fin 4), M.AgreesWith X := by
  have hex := exists_isCliquePsd_not_completable_cycleGraph (m := 4) (by decide)
  refine ⟨?_, hex⟩
  rw [isChordal_iff_forall_isCliquePsd_completable]
  obtain ⟨M, hM, hnot⟩ := hex
  exact fun hall ↦ hnot (hall M hM)

end PaperLib.SimpleGraph
