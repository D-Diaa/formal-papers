module

public import PaperLib.Combinatorics.SimpleGraph.PosSemidefZeroForcing.OrderedSets
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Positive Semidefinite Parameters of Cartesian Product Graphs

Establishes positive semidefinite zero forcing upper bounds on Cartesian products `G □ H`,
specializes them to `T □ G` for finite trees `T`, and constructs block-structured Gram matrices
certifying `M_+^ℝ(T □ K_r) = M_+^ℂ(T □ K_r) = Z_+(T □ K_r) = r` for every finite tree `T` of
order at least two, proved under standard Lean axioms.

## Main declarations

- `PaperLib.SimpleGraph.IsPosSemidefZeroForcingSet.prod_univ`
- `PaperLib.SimpleGraph.posSemidefZeroForcingNumber_boxProd_le`
- `PaperLib.SimpleGraph.IsTree.posSemidefZeroForcingNumber_boxProd_le_natCard`
- `PaperLib.SimpleGraph.IsTree.posSemidefMaxNullity_boxProd_top`
- `PaperLib.SimpleGraph.boxProd_top_two_two`

## References

- R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011.
  DOI: `10.1201/b10959`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139020411`.
- S. M. Fallat and L. Hogben, *The minimum rank of symmetric matrices described by a graph:
  A survey*, Linear Algebra and its Applications (2007).
  DOI: `10.1016/j.laa.2007.05.036`.
- J. Ekstrand, C. Erickson, H. T. Hall, D. Hay, L. Hogben, R. Johnson, N. Kingsley, S. Osborne,
  T. Peters, J. Roat, A. Ross, D. D. Row, N. Warnberg, and M. Young, *Positive semidefinite zero
  forcing*, Linear Algebra and its Applications (2013).
  DOI: `10.1016/j.laa.2013.05.020`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.Matrix
open scoped ComplexOrder

section BoxProducts

variable {V W : Type*}

private lemma posSemidefForcingStep_prod_univ {G : SimpleGraph V} {H : SimpleGraph W}
    (B : Set V) :
    posSemidefForcingStep G B ×ˢ (Set.univ : Set W) ⊆
      posSemidefForcingStep (G □ H) (B ×ˢ Set.univ) := by
  rintro ⟨w, b⟩ ⟨hw_step, _⟩
  rcases hw_step with hwB | ⟨u, huB, hw_not_B, hadj_uw, huniq⟩
  · exact Or.inl ⟨hwB, trivial⟩
  · refine Or.inr ⟨(u, b), ⟨huB, trivial⟩, fun h ↦ hw_not_B h.1,
      boxProd_adj_left.mpr hadj_uw, ?_⟩
    rintro ⟨z, c⟩ hzc hr hadj_ub_zc
    have hz_not_B : z ∉ B := fun h ↦ hzc ⟨h, trivial⟩
    have hadj_and_eq : G.Adj u z ∧ b = c := by
      rcases boxProd_adj.mp hadj_ub_zc with ⟨hg, hbc⟩ | ⟨_, huz⟩
      · exact ⟨hg, hbc⟩
      · exact False.elim (hz_not_B ((show u = z from huz) ▸ huB))
    have hreach_G : (G.induce Bᶜ).Reachable ⟨w, hw_not_B⟩ ⟨z, hz_not_B⟩ := by
      obtain ⟨p⟩ := hr
      have hwalk : ∀ {x y : ↑((B ×ˢ (Set.univ : Set W))ᶜ : Set (V × W))},
          Walk ((G □ H).induce (B ×ˢ (Set.univ : Set W))ᶜ) x y →
          (G.induce Bᶜ).Reachable ⟨x.1.1, fun hx ↦ x.2 ⟨hx, trivial⟩⟩
            ⟨y.1.1, fun hy ↦ y.2 ⟨hy, trivial⟩⟩ := by
        intro x y q
        induction q with
        | nil => exact Reachable.refl _
        | @cons s t r hst q_rest ih =>
            rcases boxProd_adj.mp hst with ⟨hg, _⟩ | ⟨_, hfst_eq⟩
            · exact (Adj.reachable
                (show (G.induce Bᶜ).Adj ⟨s.1.1, fun hx ↦ s.2 ⟨hx, trivial⟩⟩
                  ⟨t.1.1, fun ht ↦ t.2 ⟨ht, trivial⟩⟩ from hg)).trans ih
            · have hsub_eq : (⟨s.1.1, fun hx ↦ s.2 ⟨hx, trivial⟩⟩ : ↑(Bᶜ : Set V)) =
                  ⟨t.1.1, fun ht ↦ t.2 ⟨ht, trivial⟩⟩ := Subtype.ext hfst_eq
              exact hsub_eq ▸ ih
      exact hwalk p
    have hzw : z = w := huniq z hz_not_B hreach_G hadj_and_eq.1
    exact Prod.ext hzw hadj_and_eq.2.symm

/-- Lifting a positive semidefinite zero forcing set `X` of a finite graph `G` to `X ×ˢ Set.univ`
yields a positive semidefinite zero forcing set of `G □ H`. -/
theorem IsPosSemidefZeroForcingSet.prod_univ [Finite V] {G : SimpleGraph V} (H : SimpleGraph W)
    {X : Set V} (hX : IsPosSemidefZeroForcingSet G X) :
    IsPosSemidefZeroForcingSet (G □ H) (X ×ˢ Set.univ) := by
  have hiter : ∀ n : ℕ, ((posSemidefForcingStep G)^[n] X) ×ˢ (Set.univ : Set W) ⊆
      (posSemidefForcingStep (G □ H))^[n] (X ×ˢ Set.univ) := by
    intro n; induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (posSemidefForcingStep_prod_univ _).trans (posSemidefForcingStep_mono ih)
  have hcl : ((posSemidefForcingStep G)^[Nat.card V] X) ×ˢ (Set.univ : Set W) ⊆
      posSemidefForcingClosure (G □ H) (X ×ˢ Set.univ) := by
    refine (hiter (Nat.card V)).trans ?_
    clear hiter
    induction (Nat.card V) with
    | zero => exact subset_posSemidefForcingClosure (G □ H) _
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (posSemidefForcingStep_mono ih).trans
          (posSemidefForcingStep_closure (G □ H) _).le
  rw [posSemidefForcingStep_iterate_natCard_eq_closure G X,
    show posSemidefForcingClosure G X = Set.univ from hX, Set.univ_prod_univ] at hcl
  exact Set.eq_univ_of_subset hcl rfl

private lemma posSemidefZeroForcingNumber_boxProd_le_left [Finite V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    posSemidefZeroForcingNumber (G □ H) ≤ posSemidefZeroForcingNumber G * Nat.card W := by
  obtain ⟨X, hX, hX_card⟩ := exists_isPosSemidefZeroForcingSet_ncard_eq G
  have hprod := hX.prod_univ H
  have hcard : (X ×ˢ (Set.univ : Set W)).ncard = X.ncard * Nat.card W := by
    rw [Set.ncard_prod, Set.ncard_univ]
  exact (posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet hprod).trans_eq
    (hcard.trans (by rw [hX_card]))

/-- **Cartesian product upper bound on `Z_+`**:
`posSemidefZeroForcingNumber (G □ H) ≤ min (posSemidefZeroForcingNumber G * Nat.card W)
(posSemidefZeroForcingNumber H * Nat.card V)`. -/
theorem posSemidefZeroForcingNumber_boxProd_le [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    posSemidefZeroForcingNumber (G □ H) ≤
      min (posSemidefZeroForcingNumber G * Nat.card W)
        (posSemidefZeroForcingNumber H * Nat.card V) := by
  refine le_min (posSemidefZeroForcingNumber_boxProd_le_left G H) ?_
  rw [Iso.posSemidefZeroForcingNumber_eq (boxProdComm G H)]
  exact posSemidefZeroForcingNumber_boxProd_le_left H G

/-- If `T` is a finite tree and `G` is a finite graph, then
`posSemidefZeroForcingNumber (T □ G) ≤ Nat.card W`. -/
theorem IsTree.posSemidefZeroForcingNumber_boxProd_le_natCard [Finite V] [Finite W]
    {T : SimpleGraph V} (hT : T.IsTree) (G : SimpleGraph W) :
    posSemidefZeroForcingNumber (T □ G) ≤ Nat.card W := by
  have h := posSemidefZeroForcingNumber_boxProd_le T G
  rw [IsTree.posSemidefZeroForcingNumber_eq_one hT, one_mul] at h
  exact (le_min_iff.mp h).1

private noncomputable def treePathToRoot {T : SimpleGraph V} (hT : T.IsTree) (v₀ v : V) :
    T.Path v v₀ := by
  classical
  exact Classical.choice ⟨(Classical.choice (hT.1 v v₀)).toPath⟩

private noncomputable def treeParent {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    (z : {z : V // z ≠ v₀}) : V :=
  (treePathToRoot hT v₀ z.1).1.snd

private lemma treeParent_adj_and_length {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    (z : {z : V // z ≠ v₀}) :
    T.Adj z.1 (treeParent hT v₀ z) ∧
      (treePathToRoot hT v₀ (treeParent hT v₀ z)).1.length + 1 =
        (treePathToRoot hT v₀ z.1).1.length := by
  have hsub := isAcyclic_iff_subsingleton_path.mp hT.2
  have hpath : ∀ (u : V) (hu : u ≠ v₀) (q : T.Path u v₀),
      q = treePathToRoot hT v₀ u →
      T.Adj u q.1.snd ∧ (treePathToRoot hT v₀ q.1.snd).1.length + 1 = q.1.length := by
    intro u hu ⟨w, hw⟩ hq
    cases w with
    | nil => exact False.elim (hu rfl)
    | @cons _ b _ hab rest =>
        have hsnd : (Walk.cons hab rest).snd = b := Walk.snd_cons rest hab
        rw [hsnd]
        refine ⟨hab, ?_⟩
        have heq : treePathToRoot hT v₀ b = ⟨rest, hw.of_cons⟩ := (hsub b v₀).elim _ _
        rw [heq]; rfl
  exact hpath z.1 z.2 (treePathToRoot hT v₀ z.1) rfl

private lemma tree_adj_iff_treeParent {T : SimpleGraph V} (hT : T.IsTree) (v₀ u v : V) :
    T.Adj u v ↔
      (∃ hu : u ≠ v₀, treeParent hT v₀ ⟨u, hu⟩ = v) ∨
        (∃ hv : v ≠ v₀, treeParent hT v₀ ⟨v, hv⟩ = u) := by
  have hsub := isAcyclic_iff_subsingleton_path.mp hT.2
  constructor
  · intro hadj
    set qu := treePathToRoot hT v₀ u
    by_cases hv_sup : v ∈ qu.1.support
    · have hu : u ≠ v₀ := by
        rintro rfl
        have hnil : qu = Path.nil := (hsub u u).elim _ _
        rw [hnil] at hv_sup
        simp at hv_sup
        exact T.ne_of_adj hadj hv_sup.symm
      exact Or.inl ⟨hu, (hT.2.eq_snd_of_adj_start qu.2 hadj hv_sup).symm⟩
    · have hp_cons : (Walk.cons hadj.symm qu.1).IsPath :=
        (Walk.cons_isPath_iff _ _).mpr ⟨qu.2, hv_sup⟩
      have hv : v ≠ v₀ := by
        rintro rfl
        exact hv_sup (Walk.end_mem_support qu.1)
      have heq : treePathToRoot hT v₀ v = ⟨Walk.cons hadj.symm qu.1, hp_cons⟩ :=
        (hsub v v₀).elim _ _
      refine Or.inr ⟨hv, ?_⟩
      change (treePathToRoot hT v₀ v).1.snd = u
      rw [heq]
      exact Walk.snd_cons qu.1 hadj.symm
  · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · exact (treeParent_adj_and_length hT v₀ ⟨u, hu⟩).1
    · exact (treeParent_adj_and_length hT v₀ ⟨v, hv⟩).1.symm

private lemma exists_symm_inv_pair_off_diag [Fintype W] [DecidableEq W] :
    ∃ N M : Matrix W W ℝ,
      M.IsSymm ∧ N.IsSymm ∧ M * N = 1 ∧ N * M = 1 ∧
        (∀ {a b : W}, a ≠ b → (N * N) a b = (Fintype.card W : ℝ) + 2) ∧
        (∀ {a b : W}, a ≠ b →
          (M * M) a b = -(((Fintype.card W : ℝ) + 2) / (((Fintype.card W : ℝ) + 1) ^ 2))) := by
  set r : ℕ := Fintype.card W
  set s : ℝ := (1 : ℝ) / ((r : ℝ) + 1)
  let N : Matrix W W ℝ := Matrix.of fun a b ↦ (if a = b then (1 : ℝ) else 0) + 1
  let M : Matrix W W ℝ := Matrix.of fun a b ↦ (if a = b then (1 : ℝ) else 0) - s
  have hMsym : M.IsSymm := by ext a b; simp [M, eq_comm]
  have hNsym : N.IsSymm := by ext a b; simp [N, eq_comm]
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hMN : M * N = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ c : W, M a c * N c b =
        ∑ c : W, ((if a = c then (1 : ℝ) else 0) * (if c = b then 1 else 0) +
          (if a = c then 1 else 0) - s * (if c = b then 1 else 0) - s) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [M, N, Matrix.of_apply]; ring
    have hprod_ite : ∑ c : W, (if a = c then (1 : ℝ) else 0) * (if c = b then 1 else 0) =
        if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab; simp
      · refine (Finset.sum_eq_zero fun c _ ↦ ?_).trans (by simp [hab])
        by_cases hac : a = c
        · subst hac; simp [hab]
        · simp [hac]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hprod_ite]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, r, s]
    by_cases hab : a = b <;> simp [hab] <;> field_simp <;> ring
  have hNM : N * M = 1 := by
    calc N * M = Nᵀ * Mᵀ := by rw [hNsym.eq, hMsym.eq]
      _ = (M * N)ᵀ := (Matrix.transpose_mul M N).symm
      _ = 1 := by rw [hMN, Matrix.transpose_one]
  refine ⟨N, M, hMsym, hNsym, hMN, hNM, ?_, ?_⟩
  · intro a b hab
    rw [Matrix.mul_apply]
    have hsum : ∑ c : W, N a c * N c b =
        ∑ c : W, ((if a = c then (1 : ℝ) else 0) + (if c = b then 1 else 0) + 1) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hac : a = c <;> by_cases hcb : c = b
      · exact False.elim (hab (hac.trans hcb))
      · subst hac; simp [N, hcb]
      · subst hcb; simp [N, hab]
      · simp [N, hac, hcb]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [r]; ring
  · intro a b hab
    rw [Matrix.mul_apply]
    have hsum : ∑ c : W, M a c * M c b =
        ∑ c : W, (-s * (if a = c then (1 : ℝ) else 0) +
          -s * (if c = b then 1 else 0) + s ^ 2) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hac : a = c <;> by_cases hcb : c = b
      · exact False.elim (hab (hac.trans hcb))
      · subst hac; simp [M, hcb]; ring
      · subst hcb; simp [M, hab]; ring
      · simp [M, hac, hcb]; ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, r, s]
    field_simp; ring

private def treeBoxFactor [DecidableEq V] {Z : Type*} (sub par : Z → V)
    (M N : Matrix W W ℝ) : Matrix (Z × W) (V × W) ℝ :=
  fun zc ua ↦
    if ua.1 = sub zc.1 then M zc.2 ua.2
    else if ua.1 = par zc.1 then N zc.2 ua.2
    else 0

private lemma treeBoxFactor_gram_apply [Fintype W] [DecidableEq V] {Z : Type*} [Fintype Z]
    (sub par : Z → V) (hpar_ne : ∀ z : Z, sub z ≠ par z) {M N : Matrix W W ℝ}
    (hMsym : M.IsSymm) (hNsym : N.IsSymm) (u v : V) (a b : W) :
    ((treeBoxFactor sub par M N)ᴴ * treeBoxFactor sub par M N) (u, a) (v, b) =
      ∑ z : Z,
        if u = sub z then
          if v = sub z then (M * M) a b else if v = par z then (M * N) a b else 0
        else if u = par z then
          if v = sub z then (N * M) a b else if v = par z then (N * N) a b else 0
        else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hct : ∀ c : W, (treeBoxFactor sub par M N)ᴴ (u, a) (z, c) =
      treeBoxFactor sub par M N (z, c) (u, a) := fun _ ↦ rfl
  simp_rw [hct]
  dsimp only [treeBoxFactor]
  by_cases huz : u = sub z
  · subst huz
    by_cases hvz : v = sub z
    · subst hvz
      simp only [↓reduceIte, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [hMsym.apply c a]
    · by_cases hvp : v = par z
      · subst hvp
        have hpz : par z ≠ sub z := (hpar_ne z).symm
        simp only [hpz, ↓reduceIte, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [hMsym.apply c a]
      · simp [hvz, hvp]
  · by_cases hup : u = par z
    · subst hup
      have hpz : par z ≠ sub z := (hpar_ne z).symm
      by_cases hvz : v = sub z
      · subst hvz
        simp only [hpz, ↓reduceIte, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [hNsym.apply c a]
      · by_cases hvp : v = par z
        · subst hvp
          simp only [hpz, ↓reduceIte, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [hNsym.apply c a]
        · simp [hpz, hvz, hvp]
    · simp [huz, hup]

private lemma exists_mem_posSemidefPattern_boxProd_top_rank_le [Fintype V] [Nontrivial V]
    [Fintype W] [Nonempty W] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ A ∈ posSemidefPattern (T □ (⊤ : SimpleGraph W)) ℝ,
      A.rank ≤ (Fintype.card V - 1) * Fintype.card W := by
  classical
  obtain ⟨v₀, v₁, hv₀₁⟩ := exists_pair_ne V
  set r : ℕ := Fintype.card W
  have hr_pos : 1 ≤ r := Fintype.card_pos
  obtain ⟨N, M, hMsym, hNsym, hMN, hNM, hNN_off, hMM_off⟩ :=
    exists_symm_inv_pair_off_diag (W := W)
  let Z := {z : V // z ≠ v₀}
  let par : Z → V := treeParent hT v₀
  let F : Matrix (Z × W) (V × W) ℝ := treeBoxFactor Subtype.val par M N
  have hpar_ne : ∀ z : Z, z.1 ≠ par z := fun z ↦
    T.ne_of_adj (treeParent_adj_and_length hT v₀ z).1
  have hno_two_cycle : ∀ z₁ z₂ : Z, par z₁ = z₂.1 → par z₂ ≠ z₁.1 := by
    intro z₁ z₂ hp1 hp2
    have hl1 := (treeParent_adj_and_length hT v₀ z₁).2
    have hl2 := (treeParent_adj_and_length hT v₀ z₂).2
    dsimp only [par] at hp1 hp2
    rw [hp1] at hl1; rw [hp2] at hl2; omega
  let blk (u v : V) (a b : W) (z : Z) : ℝ :=
    if u = z.1 then if v = z.1 then (M * M) a b else if v = par z then (M * N) a b else 0
    else if u = par z then
      if v = z.1 then (N * M) a b else if v = par z then (N * N) a b else 0
    else 0
  have hblock_prod : ∀ (u v : V) (a b : W),
      (Fᴴ * F) (u, a) (v, b) = ∑ z : Z, blk u v a b z :=
    fun u v a b ↦ treeBoxFactor_gram_apply Subtype.val par hpar_ne hMsym hNsym u v a b
  refine ⟨Fᴴ * F, ⟨Matrix.posSemidef_conjTranspose_mul_self F, ?_⟩, ?_⟩
  · rintro ⟨u, a⟩ ⟨v, b⟩ huv_ne
    rw [hblock_prod u v a b]
    by_cases huv : u = v
    · subst huv
      have hab : a ≠ b := fun h ↦ huv_ne (Prod.ext rfl h)
      have hadj_top : (T □ (⊤ : SimpleGraph W)).Adj (u, a) (u, b) := boxProd_adj_right.mpr hab
      simp only [hadj_top, iff_true]
      set children : Finset Z := Finset.univ.filter fun z : Z ↦ u = par z
      by_cases hu0 : u = v₀
      · have hsum_eq : (∑ z : Z, blk u u a b z) = (children.card : ℝ) * ((r : ℝ) + 2) := by
          have h1 : ∀ z : Z, blk u u a b z = if u = par z then ((r : ℝ) + 2) else 0 := by
            intro z
            have hz0 : u ≠ z.1 := hu0 ▸ z.2.symm
            by_cases hup : u = par z <;>
              simp [blk, hz0, hup, (hpar_ne z).symm, hNN_off hab, r]
          simp_rw [h1]; simp [children, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]; ring
        have hchild_ne : children.Nonempty := by
          obtain ⟨p₀⟩ := hT.1 v₀ v₁
          rcases p₀ with _ | @⟨_, w, _, hadj_vw, _⟩
          · exact False.elim (hv₀₁ rfl)
          · rcases (tree_adj_iff_treeParent hT v₀ v₀ w).mp hadj_vw with ⟨h0, _⟩ | ⟨hw, hpw⟩
            exacts [False.elim (h0 rfl),
              ⟨⟨w, hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0.trans hpw.symm⟩⟩]
        have hc_pos : (1 : ℝ) ≤ (children.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hchild_ne
        have hval_pos : 0 < (children.card : ℝ) * ((r : ℝ) + 2) := by positivity
        rw [hsum_eq]
        exact ne_of_gt hval_pos
      · let z₀ : Z := ⟨u, hu0⟩
        have hsum_eq : (∑ z : Z, blk u u a b z) =
            -(((r : ℝ) + 2) / (((r : ℝ) + 1) ^ 2)) + (children.card : ℝ) * ((r : ℝ) + 2) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
          have hz₀_t : blk u u a b z₀ = -(((r : ℝ) + 2) / (((r : ℝ) + 1) ^ 2)) := by
            simp [blk, z₀, hMM_off hab, r]
          have herase : ∑ z ∈ Finset.univ.erase z₀, blk u u a b z =
              (children.card : ℝ) * ((r : ℝ) + 2) := by
            have hcongr : ∀ z ∈ Finset.univ.erase z₀,
                blk u u a b z = if u = par z then ((r : ℝ) + 2) else 0 := by
              intro z hz
              have hne_z : u ≠ z.1 := fun h ↦ (Finset.ne_of_mem_erase hz) (Subtype.ext h.symm)
              by_cases hup : u = par z <;> simp [blk, hne_z, hup, (hpar_ne z).symm, hNN_off hab, r]
            rw [Finset.sum_congr rfl hcongr]
            have hfilt : (Finset.univ.erase z₀).filter (fun z : Z ↦ u = par z) = children := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                true_and, and_true, children]
              exact ⟨fun ⟨_, h⟩ ↦ h,
                fun h ↦ ⟨fun heq ↦ by subst heq; exact hpar_ne z₀ h, h⟩⟩
            rw [Finset.sum_ite, hfilt]
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
          rw [hz₀_t, herase]
        have hr_cast : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
        have hfrac_lt : ((r : ℝ) + 2) / (((r : ℝ) + 1) ^ 2) < (r : ℝ) + 2 := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        have hfrac_pos : 0 < ((r : ℝ) + 2) / (((r : ℝ) + 1) ^ 2) := by positivity
        rw [hsum_eq]; by_cases hc0 : children.card = 0
        · simp only [hc0, Nat.cast_zero, zero_mul, add_zero]
          intro h0; linarith
        · have hc1 : (1 : ℝ) ≤ (children.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc0
          intro h0
          linarith [show (r : ℝ) + 2 ≤ (children.card : ℝ) * ((r : ℝ) + 2) by nlinarith]
    · have huv_ne' : u ≠ v := huv
      by_cases hadj_uv : T.Adj u v
      · rcases (tree_adj_iff_treeParent hT v₀ u v).mp hadj_uv with ⟨hu, hpu⟩ | ⟨hv, hpv⟩
        · let z₀ : Z := ⟨u, hu⟩
          have hsum_single : (∑ z : Z, blk u v a b z) = (1 : Matrix W W ℝ) a b := by
            rw [← Finset.sum_subset (Finset.subset_univ {z₀})]
            · have hpar_z0 : par z₀ = v := hpu
              simp only [Finset.sum_singleton, blk, z₀, huv_ne'.symm, hpar_z0, ↓reduceIte, hMN]
            · intro z _ hzz₀
              have huz : u ≠ z.1 := fun h ↦
                (Finset.notMem_singleton.mp hzz₀) (Subtype.ext h.symm)
              by_cases hup : u = par z
              · have hvz : v ≠ z.1 := fun hvz ↦ hno_two_cycle z₀ z (hpu.trans hvz) hup.symm
                have hvp : v ≠ par z := fun hvp ↦ huv (hup.trans hvp.symm)
                simp only [blk, hup, hvz, hvp, ↓reduceIte, ite_self]
              · simp only [blk, huz, hup, ↓reduceIte]
          rw [hsum_single, Matrix.one_apply]; simp [boxProd_adj, hadj_uv, huv]
        · let z₀ : Z := ⟨v, hv⟩
          have hsum_single : (∑ z : Z, blk u v a b z) = (1 : Matrix W W ℝ) a b := by
            rw [← Finset.sum_subset (Finset.subset_univ {z₀})]
            · have hpar_z0 : par z₀ = u := hpv
              simp only [Finset.sum_singleton, blk, z₀, huv_ne', hpar_z0, ↓reduceIte, hNM]
            · intro z _ hzz₀
              have hvz : v ≠ z.1 := fun h ↦
                (Finset.notMem_singleton.mp hzz₀) (Subtype.ext h.symm)
              by_cases huz : u = z.1
              · have hvp : v ≠ par z := fun hvp ↦ hno_two_cycle z₀ z (hpv.trans huz) hvp.symm
                simp only [blk, huz, hvz, hvp, ↓reduceIte]
              · by_cases hup : u = par z
                · have hvp : v ≠ par z := fun hvp ↦ huv (hup.trans hvp.symm)
                  simp only [blk, hup, hvz, hvp, ↓reduceIte, ite_self]
                · simp only [blk, huz, hup, ↓reduceIte]
          rw [hsum_single, Matrix.one_apply]; simp [boxProd_adj, hadj_uv, huv]
      · have hsum_zero : (∑ z : Z, blk u v a b z) = 0 := by
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases huz : u = z.1
          · have hvz : v ≠ z.1 := fun h ↦ huv (huz.trans h.symm)
            have hvp : v ≠ par z := fun hvp ↦
              hadj_uv (huz ▸ hvp ▸ (treeParent_adj_and_length hT v₀ z).1)
            simp only [blk, huz, hvz, hvp, ↓reduceIte]
          · by_cases hup : u = par z
            · have hvz : v ≠ z.1 := fun hvz ↦
                hadj_uv (hup ▸ hvz ▸ (treeParent_adj_and_length hT v₀ z).1.symm)
              have hvp : v ≠ par z := fun hvp ↦ huv (hup.trans hvp.symm)
              simp only [blk, hup, hvz, hvp, ↓reduceIte, ite_self]
            · simp only [blk, huz, hup, ↓reduceIte]
        rw [hsum_zero]; simp [boxProd_adj, hadj_uv, huv]
  · have hcard_Z : Fintype.card Z = Fintype.card V - 1 := by
      have h1 : Fintype.card Z = (Finset.univ.erase v₀).card :=
        Fintype.card_of_subtype (Finset.univ.erase v₀) fun x ↦ by simp [ne_eq]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
    rw [Matrix.rank_conjTranspose_mul_self]
    exact F.rank_le_card_height.trans_eq (by rw [Fintype.card_prod, hcard_Z])

/-- **Exact positive semidefinite parameters for `T □ K_r`**: for every finite tree `T` of order
at least two and every finite vertex type `W` (representing `K_r = (⊤ : SimpleGraph W)` with
`r = Fintype.card W`),
`posSemidefMaxNullity (T □ K_r) ℝ = Fintype.card W`,
`posSemidefMaxNullity (T □ K_r) ℂ = Fintype.card W`, and
`posSemidefZeroForcingNumber (T □ K_r) = Fintype.card W`. -/
theorem IsTree.posSemidefMaxNullity_boxProd_top [Fintype V] [Nontrivial V] [Fintype W]
    {T : SimpleGraph V} (hT : T.IsTree) :
    posSemidefMaxNullity (T □ (⊤ : SimpleGraph W)) ℝ = Fintype.card W ∧
      posSemidefMaxNullity (T □ (⊤ : SimpleGraph W)) ℂ = Fintype.card W ∧
      posSemidefZeroForcingNumber (T □ (⊤ : SimpleGraph W)) = Fintype.card W := by
  cases isEmpty_or_nonempty W with
  | inl hEW =>
      have hEVW : IsEmpty (V × W) := by infer_instance
      have hz : posSemidefZeroForcingNumber (T □ (⊤ : SimpleGraph W)) = 0 := by
        have hempty := (isPosSemidefZeroForcingSet_empty_iff (T □ (⊤ : SimpleGraph W))).mpr hEVW
        exact Nat.eq_zero_of_le_zero <|
          (posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet hempty).trans_eq
            (Set.ncard_empty (V × W))
      have hmR := posSemidefMaxNullity_le_posSemidefZeroForcingNumber (T □ (⊤ : SimpleGraph W)) ℝ
      have hmC := posSemidefMaxNullity_le_posSemidefZeroForcingNumber (T □ (⊤ : SimpleGraph W)) ℂ
      have hcW : Fintype.card W = 0 := Fintype.card_eq_zero
      omega
  | inr hNEW =>
      have hz_le : posSemidefZeroForcingNumber (T □ (⊤ : SimpleGraph W)) ≤ Fintype.card W := by
        simpa [Nat.card_eq_fintype_card] using
          IsTree.posSemidefZeroForcingNumber_boxProd_le_natCard hT (⊤ : SimpleGraph W)
      obtain ⟨A, hA, hrk⟩ := exists_mem_posSemidefPattern_boxProd_top_rank_le (W := W) hT
      have hmr_le : posSemidefMinRank (T □ (⊤ : SimpleGraph W)) ℝ ≤
          (Fintype.card V - 1) * Fintype.card W :=
        (posSemidefMinRank_le hA).trans hrk
      have hsumR := posSemidefMinRank_add_posSemidefMaxNullity_eq_card (T □ (⊤ : SimpleGraph W)) ℝ
      rw [Fintype.card_prod] at hsumR
      have hv_ge : 2 ≤ Fintype.card V := Fintype.one_lt_card
      have hsplit : Fintype.card V * Fintype.card W =
          (Fintype.card V - 1) * Fintype.card W + Fintype.card W := by
        have hv1 : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
        conv_lhs => rw [hv1]
        ring
      have hmR_ge : Fintype.card W ≤ posSemidefMaxNullity (T □ (⊤ : SimpleGraph W)) ℝ := by omega
      have hRC := posSemidefMaxNullity_real_le_complex (T □ (⊤ : SimpleGraph W))
      have hCZ := posSemidefMaxNullity_le_posSemidefZeroForcingNumber (T □ (⊤ : SimpleGraph W)) ℂ
      omega

/-- Nontrivial evaluation on `(⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))`
(`K₂ □ K₂ ≅ C₄`): `Z_+ = 2`, `M_+^ℝ = 2`, and `OS = 2`. -/
theorem boxProd_top_two_two :
    posSemidefZeroForcingNumber ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) = 2 ∧
      posSemidefMaxNullity ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) ℝ = 2 ∧
      orderedVertexNumber ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) = 2 := by
  have htree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · by_cases huv : u = v
      · subst huv; exact ⟨Walk.nil⟩
      · exact ⟨Walk.cons huv Walk.nil⟩
    · intro v c hc
      have h3 := hc.three_le_length
      have hlen : c.support.tail.length ≤ Fintype.card (Fin 2) :=
        ((Walk.isCycle_def c).mp hc).2.2.length_le_card
      simp [Walk.length_support] at hlen
      omega
  obtain ⟨hmR, _, hZ⟩ := IsTree.posSemidefMaxNullity_boxProd_top htree (W := Fin 2)
  simp only [Fintype.card_fin] at hmR hZ
  have hsum := posSemidefZeroForcingNumber_add_orderedVertexNumber_eq_card
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2)))
  simp only [Fintype.card_prod, Fintype.card_fin] at hsum
  exact ⟨hZ, hmR, by omega⟩

end BoxProducts

end PaperLib.SimpleGraph
