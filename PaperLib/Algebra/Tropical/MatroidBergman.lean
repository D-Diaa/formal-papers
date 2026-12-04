module

public import PaperLib.Algebra.Tropical.StableIntersection
public import PaperLib.Combinatorics.MatroidHodge.BergmanFan

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bergman Fans of Matroids, Flag Cones, and Unimodular Stable Intersections

This module formalizes the support of the Bergman fan $\Sigma_M$, dehomogenized affine Bergman
fans $\Sigma_{(M, e)}$, complete flat flags and flag cones $\sigma_{\mathcal{F}}$, the
Ardila–Klivans flag-cone decomposition of $\Sigma_M$ for finite loopless matroids, and unimodular
($m_{\mathbb{Z}}(C_1, C_2) = 1$) stable intersection criteria for arboreal and integral-lifting cone
pairs in $\mathbb{R}^n$:

1. **Bergman Fan Support, Affine Bergman Fans, and Flag Cones**:
   `Matroid.bergmanSupport` characterizes the tropical Bergman support $\Sigma_M \subseteq
   \mathbb{R}^\alpha$ as the locus of weight vectors attaining their minimum on every circuit of
   $M$ at least twice (with `Matroid.neg_mem_bergmanSupport` bridging to the maximum-weight
   convention), `Matroid.affineBergmanSupport` and `Matroid.affineBergmanSupportFin` define
   dehomogenized affine Bergman fans by zero-extension at a chosen element, and
   `Matroid.IsCompleteFlatFlag` together with `Matroid.flagCone` define complete chains of flats
   $\emptyset = F_0 \subset F_1 \subset \dots \subset F_{r+1} = M.\mathrm{E}$ and their cones
   $\sigma_{\mathcal{F}}$.
2. **Ardila–Klivans Flag-Cone Decomposition**:
   `Matroid.flagCone_subset_bergmanSupport` shows $\sigma_{\mathcal{F}} \subseteq \Sigma_M$ for
   every complete flat flag of any matroid, and `Matroid.bergmanSupport_eq_iUnion_flagCone` proves
   $\Sigma_M = \bigcup_{\mathcal{F}} \sigma_{\mathcal{F}}$ for every finite loopless matroid $M$ of
   rank $r + 1$ by sorting values into flat superlevel sets and refining via Steinitz flat
   insertion. Non-vacuity witnesses on $U_{2,3}$ verify both positive and negative circuit and
   flag-cone membership.
3. **Unimodular Stable Cone Pairs (`coneLatticeIndex = 1`)**:
   `PointedCone.IsStableConePair.coneLatticeIndex_eq_one_of_integral_lift`,
   `PointedCone.coneLatticeIndex_eq_one_of_arboreal_spans`, and
   `PointedCone.coneLatticeIndex_eq_one_of_arboreal_subspaces` prove that whenever every integer
   vector $w \in \mathbb{Z}^n$ decomposes into integral elements of $\mathrm{span}(C_1)$ and
   $\mathrm{span}(C_2)$, the saturated lattice sum $N_{C_1} + N_{C_2}$ equals $\mathbb{Z}^n$ and
   hence $[\mathbb{Z}^n : N_{C_1} + N_{C_2}] = 1$.

## Main declarations

- `Matroid.bergmanSupport`, `Matroid.mem_bergmanSupport_iff`, `Matroid.neg_mem_bergmanSupport`:
  Bergman fan support $\Sigma_M \subseteq \mathbb{R}^\alpha$ and negation symmetry
- `Matroid.affineBergmanSupport`, `Matroid.affineBergmanSupportFin`: affine Bergman fans
  $\Sigma_{(M, e)}$ and $\Sigma_{(M, 0)} \subseteq \mathbb{R}^n$
- `Matroid.IsCompleteFlatFlag`, `Matroid.flagCone`: complete flat flags and flag cones
  $\sigma_{\mathcal{F}}$
- `Matroid.flagCone_subset_bergmanSupport`, `Matroid.bergmanSupport_eq_iUnion_flagCone`:
  Ardila–Klivans flag-cone decomposition of $\Sigma_M$
- `PointedCone.IsStableConePair.coneLatticeIndex_eq_one_of_integral_lift`,
  `PointedCone.coneLatticeIndex_eq_one_of_arboreal_spans`,
  `PointedCone.coneLatticeIndex_eq_one_of_arboreal_subspaces`: unit lattice-index multiplicity
  $m_{\mathbb{Z}}(C_1, C_2) = 1$ for integral-lifting and arboreal pairs
-/

@[expose] public section

/-! ### 1. Bergman Fan Support, Affine Bergman Fans, and Flag Cones -/

namespace Matroid

section BergmanSupportDef

variable {α : Type*}

/-- The support $\Sigma_M \subseteq \mathbb{R}^\alpha$ of the Bergman fan of a matroid `M`:
the set of weight vectors `x : α → ℝ` whose minimum on every circuit of `M` is attained at least
twice. -/
def bergmanSupport (M : Matroid α) : Set (α → ℝ) :=
  {x : α → ℝ | ∀ C : Set α, M.IsCircuit C →
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ∀ c ∈ C, x a ≤ x c ∧ x b ≤ x c}

/-- Defining formula for `Matroid.bergmanSupport`. -/
lemma bergmanSupport_def (M : Matroid α) :
    M.bergmanSupport = {x : α → ℝ | ∀ C : Set α, M.IsCircuit C →
      ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ∀ c ∈ C, x a ≤ x c ∧ x b ≤ x c} := rfl

/-- Membership characterization for `Matroid.bergmanSupport`. -/
@[simp, grind =] lemma mem_bergmanSupport_iff {M : Matroid α} {x : α → ℝ} :
    x ∈ M.bergmanSupport ↔
      ∀ C : Set α, M.IsCircuit C →
        ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ∀ c ∈ C, x a ≤ x c ∧ x b ≤ x c := Iff.rfl

/-- Negation membership characterization for `Matroid.bergmanSupport`: `-x ∈ M.bergmanSupport` iff
on every circuit of `M`, the maximum `x`-weight is attained at least twice. -/
lemma neg_mem_bergmanSupport {M : Matroid α} {x : α → ℝ} :
    -x ∈ M.bergmanSupport ↔
      ∀ C : Set α, M.IsCircuit C →
        ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ∀ c ∈ C, x c ≤ x a ∧ x c ≤ x b := by
  simp only [mem_bergmanSupport_iff, Pi.neg_apply, neg_le_neg_iff]

/-- Adding a constant vector preserves membership in `Matroid.bergmanSupport`. -/
lemma const_add_mem_bergmanSupport {M : Matroid α} {x : α → ℝ} (hx : x ∈ M.bergmanSupport)
    (d : ℝ) : (fun i ↦ d + x i) ∈ M.bergmanSupport := by
  intro C hC
  obtain ⟨a, ha, b, hb, hab, hmin⟩ := hx C hC
  exact ⟨a, ha, b, hb, hab, fun c hc ↦
    ⟨add_le_add_right (hmin c hc).1 d, add_le_add_right (hmin c hc).2 d⟩⟩

/-- Scaling by a nonnegative real scalar preserves membership in `Matroid.bergmanSupport`. -/
lemma smul_mem_bergmanSupport_of_nonneg {M : Matroid α} {x : α → ℝ} (hx : x ∈ M.bergmanSupport)
    {t : ℝ} (ht : 0 ≤ t) : (t • x) ∈ M.bergmanSupport := by
  intro C hC
  obtain ⟨a, ha, b, hb, hab, hmin⟩ := hx C hC
  exact ⟨a, ha, b, hb, hab, fun c hc ↦
    ⟨mul_le_mul_of_nonneg_left (hmin c hc).1 ht, mul_le_mul_of_nonneg_left (hmin c hc).2 ht⟩⟩

/-- The affine Bergman fan support $\Sigma_{(M, e)} \subseteq \mathbb{R}^{\{a \in \alpha \mid a \ne
e\}}$, defined by extending weights to $0$ at $e$. -/
def affineBergmanSupport (M : Matroid α) (e : α) : Set ({a : α // a ≠ e} → ℝ) :=
  {x | Function.extend Subtype.val x (fun _ ↦ 0) ∈ M.bergmanSupport}

/-- Defining formula for `Matroid.affineBergmanSupport`. -/
lemma affineBergmanSupport_def (M : Matroid α) (e : α) :
    M.affineBergmanSupport e =
      {x | Function.extend Subtype.val x (fun _ ↦ 0) ∈ M.bergmanSupport} := rfl

/-- Membership characterization for `Matroid.affineBergmanSupport`. -/
@[simp, grind =] lemma mem_affineBergmanSupport_iff {M : Matroid α} {e : α}
    {x : {a : α // a ≠ e} → ℝ} :
    x ∈ M.affineBergmanSupport e ↔
      Function.extend Subtype.val x (fun _ ↦ 0) ∈ M.bergmanSupport := Iff.rfl

/-- Dehomogenized affine Bergman fan support $\Sigma_{(M, 0)} \subseteq \mathbb{R}^n$ for a
matroid `M` on `Fin (n + 1)` obtained by setting the $0$-th coordinate to $0$. -/
def affineBergmanSupportFin {n : ℕ} (M : Matroid (Fin (n + 1))) : Set (Fin n → ℝ) :=
  {x | Fin.cons 0 x ∈ M.bergmanSupport}

/-- Defining formula for `Matroid.affineBergmanSupportFin`. -/
lemma affineBergmanSupportFin_def {n : ℕ} (M : Matroid (Fin (n + 1))) :
    M.affineBergmanSupportFin = {x | Fin.cons 0 x ∈ M.bergmanSupport} := rfl

/-- Membership characterization for `Matroid.affineBergmanSupportFin`. -/
@[simp, grind =] lemma mem_affineBergmanSupportFin_iff {n : ℕ} {M : Matroid (Fin (n + 1))}
    {x : Fin n → ℝ} :
    x ∈ M.affineBergmanSupportFin ↔ Fin.cons 0 x ∈ M.bergmanSupport := Iff.rfl

/-- A complete flag of flats $\emptyset = F_0 \subset F_1 \subset \dots \subset F_{r+1} =
M.\mathrm{E}$ of length $r + 1$ in a matroid `M`. -/
def IsCompleteFlatFlag (M : Matroid α) (r : ℕ) (F : Fin (r + 2) → Set α) : Prop :=
  F 0 = ∅ ∧ F (Fin.last (r + 1)) = M.E ∧ (∀ i, M.IsFlat (F i)) ∧ StrictMono F

/-- Defining formula for `Matroid.IsCompleteFlatFlag`. -/
lemma isCompleteFlatFlag_def (M : Matroid α) (r : ℕ) (F : Fin (r + 2) → Set α) :
    M.IsCompleteFlatFlag r F =
      (F 0 = ∅ ∧ F (Fin.last (r + 1)) = M.E ∧ (∀ i, M.IsFlat (F i)) ∧ StrictMono F) := rfl

/-- Characterization of `Matroid.IsCompleteFlatFlag`. -/
@[simp, grind =] lemma isCompleteFlatFlag_iff {M : Matroid α} {r : ℕ}
    {F : Fin (r + 2) → Set α} :
    M.IsCompleteFlatFlag r F ↔
      F 0 = ∅ ∧ F (Fin.last (r + 1)) = M.E ∧ (∀ i, M.IsFlat (F i)) ∧ StrictMono F := Iff.rfl

/-- The flag cone $\sigma_{\mathcal{F}} \subseteq \mathbb{R}^\alpha$ associated with a flag
$F_0 \subseteq F_1 \subseteq \dots \subseteq F_{r+1}$, consisting of weight vectors `x : α → ℝ`
satisfying `x b ≤ x a` whenever `i ≤ j`, `a ∈ F i`, and `b ∈ F j \ F (j - 1)`. -/
def flagCone (M : Matroid α) {r : ℕ} (F : Fin (r + 2) → Set α) : Set (α → ℝ) :=
  {x : α → ℝ | ∀ (i j : Fin (r + 2)), i ≤ j →
    ∀ a ∈ F i, ∀ b ∈ F j \ F ⟨j.1 - 1, by omega⟩, a ∈ M.E → b ∈ M.E → x b ≤ x a}

/-- Defining formula for `Matroid.flagCone`. -/
lemma flagCone_def (M : Matroid α) {r : ℕ} (F : Fin (r + 2) → Set α) :
    M.flagCone F = {x : α → ℝ | ∀ (i j : Fin (r + 2)), i ≤ j →
      ∀ a ∈ F i, ∀ b ∈ F j \ F ⟨j.1 - 1, by omega⟩, a ∈ M.E → b ∈ M.E → x b ≤ x a} := rfl

/-- Membership characterization for `Matroid.flagCone`. -/
@[simp, grind =] lemma mem_flagCone_iff {M : Matroid α} {r : ℕ} {F : Fin (r + 2) → Set α}
    {x : α → ℝ} :
    x ∈ M.flagCone F ↔
      ∀ (i j : Fin (r + 2)), i ≤ j →
        ∀ a ∈ F i, ∀ b ∈ F j \ F ⟨j.1 - 1, by omega⟩, a ∈ M.E → b ∈ M.E → x b ≤ x a := Iff.rfl

/-- Successor-step characterization of `Matroid.flagCone` for monotone flags `F` of subsets of
`M.E`. -/
lemma mem_flagCone_iff_succ {M : Matroid α} {r : ℕ} {F : Fin (r + 2) → Set α}
    (hF : Monotone F) (hFE : ∀ k, F k ⊆ M.E) {x : α → ℝ} :
    x ∈ M.flagCone F ↔
      ∀ j : Fin (r + 1), ∀ a ∈ F j.succ, ∀ b ∈ F j.succ \ F j.castSucc, x b ≤ x a := by
  constructor
  · intro hx j a ha b hb
    exact hx j.succ j.succ le_rfl a ha b hb (hFE _ ha) (hFE _ hb.1)
  · intro hsucc i j hij a ha b hb _ _
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp at hb
    · have ha' : a ∈ F k.succ := hF hij ha
      exact hsucc k a ha' b hb

/-- Every flag cone of a complete flat flag is contained in `M.bergmanSupport`. -/
theorem flagCone_subset_bergmanSupport {M : Matroid α} {r : ℕ}
    {F : Fin (r + 2) → Set α} (hF : M.IsCompleteFlatFlag r F) :
    M.flagCone F ⊆ M.bergmanSupport := by
  classical
  intro x hx C hC
  rcases hF with ⟨hF0, hFlast, hFflat, _⟩
  let S : Finset (Fin (r + 2)) := Finset.univ.filter (fun j ↦ C ⊆ F j)
  have hS_ne : S.Nonempty := ⟨Fin.last (r + 1), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hFlast ▸ hC.subset_ground⟩⟩
  let j : Fin (r + 2) := S.min' hS_ne
  have hj_mem : j ∈ S := Finset.min'_mem S hS_ne
  have hCj : C ⊆ F j := (Finset.mem_filter.mp hj_mem).2
  have hj_pos : 0 < j.1 := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hj0 : j = (0 : Fin (r + 2)) := Fin.ext h0
    obtain ⟨c₀, hc₀⟩ := hC.nonempty
    have : c₀ ∈ F 0 := hj0 ▸ hCj hc₀
    rw [hF0] at this
    exact this
  let j' : Fin (r + 2) := ⟨j.1 - 1, by omega⟩
  have hj'_lt : j' < j := Fin.lt_def.mpr (by dsimp [j']; omega)
  have hnot_sub : ¬ (C ⊆ F j') := fun hsub ↦
    not_lt_of_ge (Finset.min'_le S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)) hj'_lt
  obtain ⟨a, haC, ha_not⟩ := Set.not_subset.mp hnot_sub
  have hnot_diff : ¬ (C \ {a} ⊆ F j') := by
    intro hsub
    have ha_cl : a ∈ M.closure (C \ {a}) := hC.mem_closure_sdiff_singleton_of_mem haC
    have ha_Fj' : a ∈ F j' := by
      rw [← (hFflat j').closure]
      exact M.closure_subset_closure hsub ha_cl
    exact ha_not ha_Fj'
  obtain ⟨b, ⟨hbC, hba⟩, hb_not⟩ := Set.not_subset.mp hnot_diff
  have hab : a ≠ b := Ne.symm hba
  refine ⟨a, haC, b, hbC, hab, fun c hcC ↦ ?_⟩
  have ha_diff : a ∈ F j \ F ⟨j.1 - 1, by omega⟩ := ⟨hCj haC, ha_not⟩
  have hb_diff : b ∈ F j \ F ⟨j.1 - 1, by omega⟩ := ⟨hCj hbC, hb_not⟩
  exact ⟨hx j j le_rfl c (hCj hcC) a ha_diff (hC.subset_ground hcC) (hC.subset_ground haC),
    hx j j le_rfl c (hCj hcC) b hb_diff (hC.subset_ground hcC) (hC.subset_ground hbC)⟩

end BergmanSupportDef

section FlagDecomposition

variable {α : Type*} [Finite α]

private lemma isFlat_empty_aux (M : Matroid α) [M.Loopless] : M.IsFlat ∅ := by
  rw [isFlat_iff_closure_eq]
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he
  have heE : e ∈ M.E := M.closure_subset_ground ∅ he
  have hnl : M.IsNonloop e :=
    (loopless_iff_forall_isNonloop.mp ‹M.Loopless›) e heE
  have h1 : M.rk {e} = 1 := by
    rw [hnl.indep.rk_eq_ncard, Set.ncard_singleton]
  have hreq := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set ∅) heE).mp he
  have h0 : M.rk {e} = 0 := by simpa [rk_empty] using hreq
  omega

private lemma rk_lt_rk_of_isFlat_ssubset_aux {M : Matroid α} {F₁ F₂ : Set α}
    (hF₁ : M.IsFlat F₁) (hF₂ : F₂ ⊆ M.E) (hss : F₁ ⊂ F₂) :
    M.rk F₁ < M.rk F₂ := by
  obtain ⟨e, he₂, he₁⟩ := Set.exists_of_ssubset hss
  have heE : e ∈ M.E := hF₂ he₂
  have hne : M.rk (insert e F₁) ≠ M.rk F₁ := by
    intro heq
    have hmem : e ∈ M.closure F₁ :=
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set F₁) heE).mpr heq
    rw [hF₁.closure] at hmem
    exact he₁ hmem
  have hle1 : M.rk F₁ ≤ M.rk (insert e F₁) := M.rk_mono (Set.subset_insert e F₁)
  have hle2 : M.rk (insert e F₁) ≤ M.rk F₂ := M.rk_mono (Set.insert_subset he₂ hss.subset)
  omega

private lemma exists_isFlat_between_aux {M : Matroid α} {F₁ F₂ : Set α}
    (hF₁ : M.IsFlat F₁) (hF₂ : M.IsFlat F₂) (hsub : F₁ ⊆ F₂) (hgap : M.rk F₁ + 2 ≤ M.rk F₂) :
    ∃ W : Set α, M.IsFlat W ∧ F₁ ⊂ W ∧ W ⊂ F₂ := by
  have hss : F₁ ⊂ F₂ := ⟨hsub, fun h ↦ by have hEq := hsub.antisymm h; subst hEq; omega⟩
  obtain ⟨e, he₂, he₁⟩ := Set.exists_of_ssubset hss
  have heE : e ∈ M.E := hF₂.subset_ground he₂
  have hinsE : insert e F₁ ⊆ M.E := Set.insert_subset heE hF₁.subset_ground
  have hrk_ins : M.rk (insert e F₁) = M.rk F₁ + 1 := by
    have hle : M.rk (insert e F₁) ≤ M.rk F₁ + 1 := M.rk_insert_le (M.isRkFinite_set F₁) e
    have hlt : M.rk F₁ < M.rk (insert e F₁) :=
      rk_lt_rk_of_isFlat_ssubset_aux hF₁ hinsE (Set.ssubset_insert he₁)
    omega
  refine ⟨M.closure (insert e F₁), M.isFlat_closure _, ?_, ?_⟩
  · exact ⟨(Set.subset_insert e F₁).trans (M.subset_closure _ hinsE),
      fun h ↦ he₁ (h (M.mem_closure_of_mem (Set.mem_insert e F₁) hinsE))⟩
  · have hWsub : M.closure (insert e F₁) ⊆ F₂ := by
      rw [← hF₂.closure]
      exact M.closure_subset_closure (Set.insert_subset he₂ hsub)
    have hWrk : M.rk (M.closure (insert e F₁)) = M.rk F₁ + 1 := by rw [rk_closure_eq, hrk_ins]
    refine ⟨hWsub, fun h ↦ ?_⟩
    have hEq := hWsub.antisymm h
    rw [hEq] at hWrk
    omega

private lemma exists_rk_jump_of_lt {m r : ℕ} (f : Fin (m + 1) → ℕ)
    (hf0 : f 0 = 0) (hflast : f (Fin.last m) = r + 1) (hm : m < r + 1) :
    ∃ k : Fin m, f k.castSucc + 2 ≤ f k.succ := by
  by_contra hno
  push Not at hno
  have hbound : ∀ (i : ℕ) (hi : i < m + 1), f ⟨i, hi⟩ ≤ i := by
    intro i
    induction i with
    | zero => intro _; simpa using hf0.le
    | succ j ih =>
      intro hj
      let k : Fin m := ⟨j, by omega⟩
      have h1 : f k.succ ≤ f k.castSucc + 1 := by have := hno k; omega
      have h2 := ih (by omega)
      change f ⟨j + 1, hj⟩ ≤ f ⟨j, by omega⟩ + 1 at h1
      omega
  have hlast := hbound m (Nat.lt_succ_self m)
  change f (Fin.last m) ≤ m at hlast
  omega

omit [Finite α] in
private def insertFlatAt {m : ℕ} (G : Fin (m + 1) → Set α) (k₀ : Fin m) (W : Set α) :
    Fin ((m + 1) + 1) → Set α := fun t ↦
  if h1 : t.1 ≤ k₀.1 then G ⟨t.1, by omega⟩
  else if h2 : t.1 = k₀.1 + 1 then W
  else G ⟨t.1 - 1, by omega⟩

omit [Finite α] in
private lemma insertFlatAt_le {m : ℕ} (G : Fin (m + 1) → Set α) (k₀ : Fin m) (W : Set α)
    {t : Fin ((m + 1) + 1)} (ht : t.1 ≤ k₀.1) :
    insertFlatAt G k₀ W t = G ⟨t.1, by omega⟩ := by
  dsimp only [insertFlatAt]
  split_ifs
  rfl

omit [Finite α] in
private lemma insertFlatAt_eq {m : ℕ} (G : Fin (m + 1) → Set α) (k₀ : Fin m) (W : Set α)
    {t : Fin ((m + 1) + 1)} (ht : t.1 = k₀.1 + 1) :
    insertFlatAt G k₀ W t = W := by
  dsimp only [insertFlatAt]
  split_ifs <;> first | omega | rfl

omit [Finite α] in
private lemma insertFlatAt_gt {m : ℕ} (G : Fin (m + 1) → Set α) (k₀ : Fin m) (W : Set α)
    {t : Fin ((m + 1) + 1)} (ht : k₀.1 + 1 < t.1) :
    insertFlatAt G k₀ W t = G ⟨t.1 - 1, by omega⟩ := by
  dsimp only [insertFlatAt]
  split_ifs <;> first | omega | rfl

private lemma exists_completeFlatFlag_of_chain (M : Matroid α) {r : ℕ} (hr : M.rank = r + 1)
    {x : α → ℝ} :
    ∀ (d m : ℕ) (G : Fin (m + 1) → Set α),
      (r + 1) - m = d →
      G 0 = ∅ →
      G (Fin.last m) = M.E →
      (∀ t, M.IsFlat (G t)) →
      StrictMono G →
      (∀ j : Fin m, ∀ a ∈ G j.succ, ∀ b ∈ G j.succ \ G j.castSucc, x b ≤ x a) →
      ∃ F : Fin (r + 2) → Set α, M.IsCompleteFlatFlag r F ∧ x ∈ M.flagCone F := by
  intro d
  induction d with
  | zero =>
    intro m G hgap hG0 hGm hGflat hGmono hGx
    have hm_le : m ≤ r + 1 := by
      have hrk_mono : StrictMono (fun t : Fin (m + 1) ↦ M.rk (G t)) := fun s t hst ↦
        rk_lt_rk_of_isFlat_ssubset_aux (hGflat s) (hGflat t).subset_ground (hGmono hst)
      have hle : ∀ (i : ℕ) (hi : i < m + 1), i ≤ M.rk (G ⟨i, hi⟩) := by
        intro i
        induction i with
        | zero => intro _; exact Nat.zero_le _
        | succ j ih =>
          intro hj
          have hlt := hrk_mono (show (⟨j, by omega⟩ : Fin (m + 1)) < ⟨j + 1, hj⟩ from
            Fin.lt_def.mpr (Nat.lt_succ_self j))
          have := ih (by omega)
          dsimp only at hlt
          omega
      have hlast := hle m (Nat.lt_succ_self m)
      change m ≤ M.rk (G (Fin.last m)) at hlast
      rw [hGm, rk_ground, hr] at hlast
      exact hlast
    have hm_eq : m = r + 1 := by omega
    subst hm_eq
    refine ⟨G, ⟨hG0, hGm, hGflat, hGmono⟩, ?_⟩
    exact (mem_flagCone_iff_succ hGmono.monotone (fun k ↦ (hGflat k).subset_ground)).mpr hGx
  | succ d' ih =>
    intro m G hgap hG0 hGm hGflat hGmono hGx
    have hm_lt : m < r + 1 := by omega
    have hrk0 : M.rk (G 0) = 0 := by rw [hG0, rk_empty]
    have hrklast : M.rk (G (Fin.last m)) = r + 1 := by rw [hGm, rk_ground, hr]
    obtain ⟨k₀, hjump⟩ := exists_rk_jump_of_lt (fun t ↦ M.rk (G t)) hrk0 hrklast hm_lt
    obtain ⟨W, hWflat, hW_lo, hW_hi⟩ := exists_isFlat_between_aux
      (hGflat k₀.castSucc) (hGflat k₀.succ)
      (hGmono.monotone (Fin.castSucc_le_succ k₀)) hjump
    let G' := insertFlatAt G k₀ W
    have hG'0 : G' 0 = ∅ := by
      change insertFlatAt G k₀ W 0 = ∅
      rw [insertFlatAt_le G k₀ W (by simp)]
      exact hG0
    have hG'last : G' (Fin.last (m + 1)) = M.E := by
      have hk₀_lt : k₀.1 < m := k₀.2
      change insertFlatAt G k₀ W (Fin.last (m + 1)) = M.E
      rw [insertFlatAt_gt G k₀ W (by simp only [Fin.val_last]; omega)]
      exact hGm
    have hG'flat : ∀ t, M.IsFlat (G' t) := by
      intro t
      dsimp only [G', insertFlatAt]
      split_ifs
      · exact hGflat _
      · exact hWflat
      · exact hGflat _
    have hG'mono : StrictMono G' := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      dsimp only [G']
      by_cases hi1 : i.1 < k₀.1
      · rw [insertFlatAt_le G k₀ W (by simp only [Fin.val_castSucc]; omega),
          insertFlatAt_le G k₀ W (by simp only [Fin.val_succ]; omega)]
        exact hGmono (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
      · by_cases hi2 : i.1 = k₀.1
        · rw [insertFlatAt_le G k₀ W (by simp only [Fin.val_castSucc]; omega),
            insertFlatAt_eq G k₀ W (by simp only [Fin.val_succ]; omega)]
          have hidx : (⟨i.castSucc.1, by simp only [Fin.val_castSucc]; omega⟩ : Fin (m + 1)) =
              k₀.castSucc :=
            Fin.ext (by simp only [Fin.val_castSucc]; omega)
          rw [hidx]
          exact hW_lo
        · by_cases hi3 : i.1 = k₀.1 + 1
          · rw [insertFlatAt_eq G k₀ W (by simp only [Fin.val_castSucc]; omega),
              insertFlatAt_gt G k₀ W (by simp only [Fin.val_succ]; omega)]
            have hidx : (⟨i.succ.1 - 1, by omega⟩ : Fin (m + 1)) = k₀.succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [hidx]
            exact hW_hi
          · rw [insertFlatAt_gt G k₀ W (by simp only [Fin.val_castSucc]; omega),
              insertFlatAt_gt G k₀ W (by simp only [Fin.val_succ]; omega)]
            exact hGmono (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
    have hG'x : ∀ j : Fin (m + 1), ∀ a ∈ G' j.succ, ∀ b ∈ G' j.succ \ G' j.castSucc, x b ≤ x a := by
      intro j a ha b hb
      dsimp only [G'] at ha hb
      by_cases hj1 : j.1 < k₀.1
      · rw [insertFlatAt_le G k₀ W (by simp only [Fin.val_succ]; omega)] at ha hb
        rw [insertFlatAt_le G k₀ W (by simp only [Fin.val_castSucc]; omega)] at hb
        exact hGx ⟨j.1, by omega⟩ a ha b hb
      · by_cases hj2 : j.1 = k₀.1
        · rw [insertFlatAt_eq G k₀ W (by simp only [Fin.val_succ]; omega)] at ha hb
          rw [insertFlatAt_le G k₀ W (by simp only [Fin.val_castSucc]; omega)] at hb
          have hidx : (⟨j.castSucc.1, by simp only [Fin.val_castSucc]; omega⟩ : Fin (m + 1)) =
              k₀.castSucc :=
            Fin.ext (by simp only [Fin.val_castSucc]; omega)
          rw [hidx] at hb
          exact hGx k₀ a (hW_hi.subset ha) b ⟨hW_hi.subset hb.1, hb.2⟩
        · by_cases hj3 : j.1 = k₀.1 + 1
          · rw [insertFlatAt_gt G k₀ W (by simp only [Fin.val_succ]; omega)] at ha hb
            rw [insertFlatAt_eq G k₀ W (by simp only [Fin.val_castSucc]; omega)] at hb
            have hidx : (⟨j.succ.1 - 1, by omega⟩ : Fin (m + 1)) = k₀.succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [hidx] at ha hb
            exact hGx k₀ a ha b ⟨hb.1, fun hmem ↦ hb.2 (hW_lo.subset hmem)⟩
          · rw [insertFlatAt_gt G k₀ W (by simp only [Fin.val_succ]; omega)] at ha hb
            rw [insertFlatAt_gt G k₀ W (by simp only [Fin.val_castSucc]; omega)] at hb
            have hidx1 : (⟨j.succ.1 - 1, by omega⟩ : Fin (m + 1)) =
                (⟨j.1 - 1, by omega⟩ : Fin m).succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            have hidx0 : (⟨j.castSucc.1 - 1, by omega⟩ : Fin (m + 1)) =
                (⟨j.1 - 1, by omega⟩ : Fin m).castSucc :=
              Fin.ext (by simp only [Fin.val_castSucc])
            rw [hidx1] at ha hb
            rw [hidx0] at hb
            exact hGx ⟨j.1 - 1, by omega⟩ a ha b hb
    exact ih (m + 1) G' (by omega) hG'0 hG'last hG'flat hG'mono hG'x

/-- **Ardila–Klivans Flag-Cone Decomposition (`thm:bergman`)**: for any finite loopless matroid
`M` of rank `r + 1`, the Bergman fan support `M.bergmanSupport` equals the union of the flag cones
`M.flagCone F` over all complete flat flags `F` of `M`. -/
theorem bergmanSupport_eq_iUnion_flagCone (M : Matroid α) [M.Loopless] {r : ℕ}
    (hr : M.rank = r + 1) :
    M.bergmanSupport =
      ⋃ (F : {F : Fin (r + 2) → Set α // M.IsCompleteFlatFlag r F}), M.flagCone F.1 := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    let _ := Fintype.ofFinite α
    let Efin : Finset α := M.ground_finite.toFinset
    have hEfin : (Efin : Set α) = M.E := Set.Finite.coe_toFinset _
    have hEne : Efin.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hE0 : M.E = ∅ := by rw [← hEfin, hemp]; simp
      have hr0 : M.rank = 0 := by rw [rank_def, ← eRk_ground, hE0]; simp
      omega
    let V : Finset ℝ := Efin.image x
    have hVne : V.Nonempty := hEne.image x
    let m : ℕ := V.card
    have hm_pos : 1 ≤ m := Finset.one_le_card.mpr hVne
    let iso : Fin m ≃o V := V.orderIsoOfFin rfl
    let v : Fin m → ℝ := fun k ↦ (iso (Fin.rev k)).1
    have hv_mem : ∀ k : Fin m, v k ∈ V := fun k ↦ (iso (Fin.rev k)).2
    have hv_anti : StrictAnti v := fun i j hij ↦
      Subtype.coe_lt_coe.mpr (iso.strictMono (Fin.rev_lt_rev.mpr hij))
    have hv_surj : ∀ e ∈ M.E, ∃ k : Fin m, v k = x e := by
      intro e he
      have hxV : x e ∈ V := Finset.mem_image_of_mem x ((Set.Finite.mem_toFinset _).mpr he)
      refine ⟨Fin.rev (iso.symm ⟨x e, hxV⟩), ?_⟩
      simp [v]
    let G : Fin (m + 1) → Set α := Fin.cases ∅ (fun k ↦ {e ∈ M.E | v k ≤ x e})
    have hG0 : G 0 = ∅ := rfl
    have hGm : G (Fin.last m) = M.E := by
      have hlast : Fin.last m = (⟨m - 1, by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
      rw [hlast]
      change {e ∈ M.E | v ⟨m - 1, by omega⟩ ≤ x e} = M.E
      ext e
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro he
      obtain ⟨k, hvk⟩ := hv_surj e he
      rw [← hvk]
      exact hv_anti.antitone (Fin.le_def.mpr (by simp; omega))
    have hGflat : ∀ t, M.IsFlat (G t) := by
      intro t
      rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨k, rfl⟩
      · exact isFlat_empty_aux M
      · rw [isFlat_iff_closure_eq]
        refine Set.Subset.antisymm ?_ (M.subset_closure _ (fun _ h ↦ h.1))
        intro e he
        by_contra he_not
        have heE : e ∈ M.E := M.closure_subset_ground _ he
        have hex_lt : x e < v k := by
          have : ¬ (e ∈ M.E ∧ v k ≤ x e) := he_not
          push Not at this
          exact this heE
        obtain ⟨I, hI⟩ := M.exists_isBasis {e ∈ M.E | v k ≤ x e}
        have he_clI : e ∈ M.closure I := by rwa [IsBasis.closure_eq_closure hI]
        have he_notI : e ∉ I := fun heI ↦ he_not (hI.1.1.2 heI)
        let C : Set α := M.fundCircuit e I
        have hC : M.IsCircuit C := hI.1.1.1.fundCircuit_isCircuit he_clI he_notI
        obtain ⟨a, haC, b, hbC, hab, hmin⟩ := hx C hC
        have hex_u : ∃ u ∈ C, u ≠ e ∧ x u ≤ x e := by
          by_cases hae : a = e
          · refine ⟨b, hbC, Ne.symm (hae ▸ hab), (hmin e (M.mem_fundCircuit e I)).2⟩
          · exact ⟨a, haC, hae, (hmin e (M.mem_fundCircuit e I)).1⟩
        obtain ⟨u, huC, hue, hux⟩ := hex_u
        have hu_ins : u ∈ insert e I := M.fundCircuit_subset_insert e I huC
        have huI : u ∈ I := (Set.mem_insert_iff.mp hu_ins).resolve_left hue
        have hvk_u : v k ≤ x u := (hI.1.1.2 huI).2
        linarith
    have hGmono : StrictMono G := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
        subst hi_eq
        obtain ⟨e, heEfin, hxe⟩ := Finset.mem_image.mp (hv_mem ⟨0, hm_pos⟩)
        have heE : e ∈ M.E := (Set.Finite.mem_toFinset _).mp heEfin
        refine ⟨Set.empty_subset _, fun hsub ↦ ?_⟩
        have he_mem : e ∈ G (⟨0, hm_pos⟩ : Fin m).succ := ⟨heE, hxe.ge⟩
        have : e ∈ (∅ : Set α) := hsub he_mem
        exact this
      · let k : Fin m := ⟨i.1 - 1, by omega⟩
        have hk_succ : k.succ = i.castSucc := Fin.ext (by simp [k]; omega)
        rw [← hk_succ]
        have hki : k < i := Fin.lt_def.mpr (by simp [k]; omega)
        have hlt : v i < v k := hv_anti hki
        refine ⟨fun e he ↦ ⟨he.1, le_trans hlt.le he.2⟩, fun hsub ↦ ?_⟩
        obtain ⟨e, heEfin, hxe⟩ := Finset.mem_image.mp (hv_mem i)
        have heE : e ∈ M.E := (Set.Finite.mem_toFinset _).mp heEfin
        have he_mem : e ∈ G i.succ := ⟨heE, hxe.ge⟩
        have he_prev : e ∈ G k.succ := hsub he_mem
        have : v k ≤ x e := he_prev.2
        linarith
    have hGx : ∀ j : Fin m, ∀ a ∈ G j.succ, ∀ b ∈ G j.succ \ G j.castSucc, x b ≤ x a := by
      intro j a ha b hb
      have hb_le : x b ≤ v j := by
        obtain ⟨l, hvl⟩ := hv_surj b hb.1.1
        by_cases hj0 : j.1 = 0
        · rw [← hvl]
          exact hv_anti.antitone (Fin.le_def.mpr (by omega))
        · let k : Fin m := ⟨j.1 - 1, by omega⟩
          have hk_succ : k.succ = j.castSucc := Fin.ext (by simp [k]; omega)
          have hb_not : b ∉ G k.succ := hk_succ ▸ hb.2
          have hlt : v l < v k := by
            rw [hvl]
            by_contra hle
            push Not at hle
            exact hb_not ⟨hb.1.1, hle⟩
          have hkl : k < l := hv_anti.lt_iff_gt.mp hlt
          have hkl_val : k.1 < l.1 := hkl
          dsimp [k] at hkl_val
          rw [← hvl]
          exact hv_anti.antitone (Fin.le_def.mpr (by omega))
      exact hb_le.trans ha.2
    obtain ⟨F, hF, hxF⟩ :=
      exists_completeFlatFlag_of_chain M hr ((r + 1) - m) m G rfl hG0 hGm hGflat hGmono hGx
    exact Set.mem_iUnion.mpr ⟨⟨F, hF⟩, hxF⟩
  · refine Set.iUnion_subset fun F ↦ flagCone_subset_bergmanSupport F.2

end FlagDecomposition

section BergmanUniformWitnesses

/-- The rank-`2` uniform matroid $U_{2,3}$ on `Fin 3` is loopless. -/
theorem loopless_unifOn_fin3_two :
    (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).Loopless := by
  rw [loopless_iff_forall_isNonloop]
  intro e _
  rw [← indep_singleton, unifOn_indep_iff]
  refine ⟨by simp, ?_⟩
  simp

/-- The rank-`2` uniform matroid $U_{2,3}$ on `Fin 3` has rank $2$. -/
theorem rank_unifOn_fin3_two :
    (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).rank = 2 := by
  rw [← rk_ground, unifOn_ground, unifOn_rk_eq (Set.toFinite _)]
  simp

private lemma isCircuit_unifOn_fin3_two_iff {C : Set (Fin 3)} :
    (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).IsCircuit C ↔ C = Set.univ := by
  rw [unifOn_isCircuit_iff]
  constructor
  · rintro ⟨_, hcard⟩
    have hfin : C.Finite := Set.toFinite C
    have hncard : C.ncard = 3 := by
      have hcast : (C.ncard : ℕ∞) = 3 := by rw [hfin.cast_ncard_eq]; exact hcard
      exact Nat.cast_injective hcast
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ C) (by simp [hncard])
  · rintro rfl
    refine ⟨by simp, ?_⟩
    have h3 : (Set.univ : Set (Fin 3)).ncard = 3 := by simp
    rw [← (Set.toFinite (Set.univ : Set (Fin 3))).cast_ncard_eq, h3]
    rfl

/-- Positive non-vacuity witness: `![0, -1, -1]` lies in `bergmanSupport` of $U_{2,3}$. -/
theorem mem_bergmanSupport_unifOn_fin3_two_witness :
    (![0, -1, -1] : Fin 3 → ℝ) ∈
      (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).bergmanSupport := by
  intro C hC
  rw [isCircuit_unifOn_fin3_two_iff] at hC
  subst hC
  refine ⟨1, Set.mem_univ 1, 2, Set.mem_univ 2, by decide, fun c _ ↦ ?_⟩
  fin_cases c <;> norm_num

/-- Negative non-vacuity witness: `![0, 1, 1]` does not lie in `bergmanSupport` of $U_{2,3}$
because its unique minimum on the circuit `Set.univ` is attained only at `0`. -/
theorem notMem_bergmanSupport_unifOn_fin3_two_witness :
    (![0, 1, 1] : Fin 3 → ℝ) ∉
      (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).bergmanSupport := by
  intro hmem
  obtain ⟨a, _, b, _, hab, hmin⟩ :=
    hmem Set.univ (isCircuit_unifOn_fin3_two_iff.mpr rfl)
  have ha0 : a = 0 := by
    have h0 := (hmin 0 (Set.mem_univ 0)).1
    fin_cases a <;> simp at h0 <;> norm_num at h0
    rfl
  have hb0 : b = 0 := by
    have h0 := (hmin 0 (Set.mem_univ 0)).2
    fin_cases b <;> simp at h0 <;> norm_num at h0
    rfl
  exact hab (ha0.trans hb0.symm)

/-- Complete flat flag $\emptyset \subset \{0\} \subset \{0, 1, 2\}$ in $U_{2,3}$. -/
theorem isCompleteFlatFlag_unifOn_fin3_two_witness :
    (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).IsCompleteFlatFlag 1
      (![∅, ({0} : Set (Fin 3)), Set.univ]) := by
  let _ : (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).Loopless :=
    loopless_unifOn_fin3_two
  refine ⟨rfl, ?_, fun i ↦ ?_, ?_⟩
  · simp
  · fin_cases i
    · exact isFlat_empty_aux _
    · rw [isFlat_iff_closure_eq]
      refine Set.Subset.antisymm ?_
        ((unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).subset_closure _ (by simp))
      intro e he
      by_contra he0
      have he0' : e ≠ 0 := by simpa using he0
      have hind : (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).Indep {0, e} := by
        rw [unifOn_indep_iff]
        refine ⟨by simp, ?_⟩
        rw [Set.encard_pair he0'.symm]
        exact le_rfl
      have hnot_cl :
          e ∉ (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).closure {0} := by
        have hsub0 : ({0} : Set (Fin 3)) ⊆ {0, e} :=
          Set.singleton_subset_iff.mpr (Set.mem_insert 0 {e})
        rcases (hind.subset hsub0).insert_indep_iff.mp (by rwa [Set.pair_comm]) with h | h
        · exact h.2
        · exact absurd h he0
      exact hnot_cl he
    · rw [show (![∅, ({0} : Set (Fin 3)), Set.univ] ⟨2, by omega⟩) =
          ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) by simp]
      exact (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).ground_isFlat
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    · exact ⟨Set.empty_subset _, fun h ↦ by
        have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := h (Set.mem_singleton 0)
        exact this⟩
    · refine ⟨by simp, fun h ↦ ?_⟩
      have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h (Set.mem_univ 1)
      simp at this

/-- Flag cone witness: `![0, -1, -1]` lies in `flagCone` of $\emptyset \subset \{0\} \subset
\{0, 1, 2\}$ for $U_{2,3}$. -/
theorem mem_flagCone_unifOn_fin3_two_witness :
    (![0, -1, -1] : Fin 3 → ℝ) ∈
      (unifOn ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 2).flagCone
        (![∅, ({0} : Set (Fin 3)), Set.univ]) := by
  intro i j hij a ha b hb _ _
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all

end BergmanUniformWitnesses

end Matroid

/-! ### 2. Unit Lattice-Index Multiplicity (`coneLatticeIndex = 1`) for Arboreal Pairs -/

namespace PointedCone

section UnimodularConePairs

variable {n : ℕ}

/-- If every integer vector `w : Fin n → ℤ` decomposes as `intVecToReal u₁ + intVecToReal u₂` for
some `u₁ ∈ C₁.coneLattice` and `u₂ ∈ C₂.coneLattice`, then `C₁.coneLattice ⊔ C₂.coneLattice = ⊤`
and hence `C₁.coneLatticeIndex C₂ = 1`. -/
theorem coneLatticeIndex_eq_one_of_integral_lift {C₁ C₂ : PointedCone ℝ (Fin n → ℝ)}
    (hlift : ∀ w : Fin n → ℤ, ∃ u₁ ∈ C₁.coneLattice, ∃ u₂ ∈ C₂.coneLattice,
      intVecToReal u₁ + intVecToReal u₂ = intVecToReal w) :
    PaperLib.PointedCone.coneLatticeIndex C₁ C₂ = 1 := by
  have htop : C₁.coneLattice ⊔ C₂.coneLattice = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro w
    obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := hlift w
    have hw : u₁ + u₂ = w := by
      ext i
      have hi := congrFun hsum i
      simp only [Pi.add_apply, intVecToReal_apply] at hi
      exact Int.cast_injective (α := ℝ) (by simp only [Pi.add_apply]; push_cast; exact hi)
    rw [← hw]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hu₁) (AddSubgroup.mem_sup_right hu₂)
  rw [PaperLib.PointedCone.coneLatticeIndex_def, htop, AddSubgroup.index_top]

/-- **Unimodular Stable Cone Pair (`coneLatticeIndex = 1`)**: if `(C₁, C₂)` is a stable cone pair
in $\mathbb{R}^n$ and every integer vector `w : Fin n → ℤ` lifts as
`intVecToReal u₁ + intVecToReal u₂ = intVecToReal w` with `u₁ ∈ C₁.coneLattice` and
`u₂ ∈ C₂.coneLattice`, then `PaperLib.PointedCone.coneLatticeIndex C₁ C₂ = 1`. -/
theorem IsStableConePair.coneLatticeIndex_eq_one_of_integral_lift
    {C₁ C₂ : PointedCone ℝ (Fin n → ℝ)} (h : PaperLib.PointedCone.IsStableConePair C₁ C₂)
    (hlift : ∀ w : Fin n → ℤ, ∃ u₁ ∈ C₁.coneLattice, ∃ u₂ ∈ C₂.coneLattice,
      intVecToReal u₁ + intVecToReal u₂ = intVecToReal w) :
    PaperLib.PointedCone.coneLatticeIndex C₁ C₂ = 1 := by
  have _ := h.1
  exact PointedCone.coneLatticeIndex_eq_one_of_integral_lift hlift

/-- If `C₁.coneSpan = L₁`, `C₂.coneSpan = L₂`, and every integer vector `w : Fin n → ℤ` splits
as `x + y = intVecToReal w` with `x ∈ L₁`, `y ∈ L₂`, and `x, y` having integer coordinates, then
`PaperLib.PointedCone.coneLatticeIndex C₁ C₂ = 1`. -/
theorem coneLatticeIndex_eq_one_of_integral_span_decomp
    {C₁ C₂ : PointedCone ℝ (Fin n → ℝ)} {L₁ L₂ : Submodule ℝ (Fin n → ℝ)}
    (hL₁ : C₁.coneSpan = L₁) (hL₂ : C₂.coneSpan = L₂)
    (hdecomp : ∀ w : Fin n → ℤ, ∃ x ∈ L₁, ∃ y ∈ L₂,
      x + y = intVecToReal w ∧ (∀ i, ∃ a : ℤ, x i = a) ∧ (∀ i, ∃ b : ℤ, y i = b)) :
    PaperLib.PointedCone.coneLatticeIndex C₁ C₂ = 1 := by
  classical
  refine coneLatticeIndex_eq_one_of_integral_lift fun w ↦ ?_
  obtain ⟨x, hxL, y, hyL, hxy, hxZ, hyZ⟩ := hdecomp w
  let u₁ : Fin n → ℤ := fun i ↦ (hxZ i).choose
  let u₂ : Fin n → ℤ := fun i ↦ (hyZ i).choose
  have hu₁_eq : intVecToReal u₁ = x := funext fun i ↦ (hxZ i).choose_spec.symm
  have hu₂_eq : intVecToReal u₂ = y := funext fun i ↦ (hyZ i).choose_spec.symm
  refine ⟨u₁, mem_coneLattice_iff.mpr (by rw [hu₁_eq, hL₁]; exact hxL),
    u₂, mem_coneLattice_iff.mpr (by rw [hu₂_eq, hL₂]; exact hyL), ?_⟩
  rw [hu₁_eq, hu₂_eq, hxy]

/-- **Arboreal Span Unimodular Intersection**: if `C₁.coneSpan = L₁`, `C₂.coneSpan = L₂`, and
`(C₁ ⊓ C₂).coneSpan = L₁ ⊓ L₂` where `L₁, L₂` satisfy the transverse dimension identities
`Module.finrank ℝ ↥(L₁ ⊔ L₂) = n` and
`Module.finrank ℝ ↥(L₁ ⊓ L₂) + n = Module.finrank ℝ L₁ + Module.finrank ℝ L₂`, and every integer
vector `w : Fin n → ℤ` decomposes into integer-coordinate vectors in `L₁` and `L₂`, then
`PaperLib.PointedCone.IsStableConePair C₁ C₂` and
`PaperLib.PointedCone.coneLatticeIndex C₁ C₂ = 1`. -/
theorem coneLatticeIndex_eq_one_of_arboreal_spans
    {C₁ C₂ : PointedCone ℝ (Fin n → ℝ)} {L₁ L₂ : Submodule ℝ (Fin n → ℝ)}
    (hL₁ : C₁.coneSpan = L₁) (hL₂ : C₂.coneSpan = L₂)
    (hL_inf : (C₁ ⊓ C₂).coneSpan = L₁ ⊓ L₂)
    (hsup : Module.finrank ℝ ↥(L₁ ⊔ L₂) = n)
    (hinf : Module.finrank ℝ ↥(L₁ ⊓ L₂) + n = Module.finrank ℝ L₁ + Module.finrank ℝ L₂)
    (hdecomp : ∀ w : Fin n → ℤ, ∃ x ∈ L₁, ∃ y ∈ L₂,
      x + y = intVecToReal w ∧ (∀ i, ∃ a : ℤ, x i = a) ∧ (∀ i, ∃ b : ℤ, y i = b)) :
    PaperLib.PointedCone.IsStableConePair C₁ C₂ ∧
      PaperLib.PointedCone.coneLatticeIndex C₁ C₂ = 1 := by
  refine ⟨⟨?_, ?_⟩, coneLatticeIndex_eq_one_of_integral_span_decomp hL₁ hL₂ hdecomp⟩
  · rw [hL₁, hL₂]; exact hsup
  · rw [coneDim_def, coneDim_def, coneDim_def, hL₁, hL₂, hL_inf]
    exact hinf

/-- Specialization of `coneLatticeIndex_eq_one_of_arboreal_spans` to linear subspaces viewed as
pointed cones via `PointedCone.ofSubmodule`. -/
theorem coneLatticeIndex_eq_one_of_arboreal_subspaces
    (L₁ L₂ : Submodule ℝ (Fin n → ℝ))
    (hsup : Module.finrank ℝ ↥(L₁ ⊔ L₂) = n)
    (hinf : Module.finrank ℝ ↥(L₁ ⊓ L₂) + n = Module.finrank ℝ L₁ + Module.finrank ℝ L₂)
    (hdecomp : ∀ w : Fin n → ℤ, ∃ x ∈ L₁, ∃ y ∈ L₂,
      x + y = intVecToReal w ∧ (∀ i, ∃ a : ℤ, x i = a) ∧ (∀ i, ∃ b : ℤ, y i = b)) :
    PaperLib.PointedCone.IsStableConePair
        (PointedCone.ofSubmodule L₁) (PointedCone.ofSubmodule L₂) ∧
      PaperLib.PointedCone.coneLatticeIndex
        (PointedCone.ofSubmodule L₁) (PointedCone.ofSubmodule L₂) = 1 := by
  have hspan : ∀ L : Submodule ℝ (Fin n → ℝ), (PointedCone.ofSubmodule L).coneSpan = L := fun L ↦ by
    rw [coneSpan_def]
    exact le_antisymm (Submodule.span_le.mpr fun _ h ↦ h) (fun x hx ↦ Submodule.subset_span hx)
  have hinf_cone :
      (PointedCone.ofSubmodule L₁ ⊓ PointedCone.ofSubmodule L₂).coneSpan = L₁ ⊓ L₂ := by
    have heq : PointedCone.ofSubmodule L₁ ⊓ PointedCone.ofSubmodule L₂ =
        PointedCone.ofSubmodule (L₁ ⊓ L₂) := by
      ext x; rfl
    rw [heq, hspan]
  exact coneLatticeIndex_eq_one_of_arboreal_spans (hspan L₁) (hspan L₂) hinf_cone hsup hinf hdecomp

end UnimodularConePairs

section UnimodularPlanarWitnesses

/-- First coordinate axis cone $\mathbb{R}(1, 0) \subseteq \mathbb{R}^2$. -/
def coordAxis0Cone2D : PointedCone ℝ (Fin 2 → ℝ) :=
  intRay ![1, 0] ⊔ intRay ![-1, 0]

/-- Second coordinate axis cone $\mathbb{R}(0, 1) \subseteq \mathbb{R}^2$. -/
def coordAxis1Cone2D : PointedCone ℝ (Fin 2 → ℝ) :=
  intRay ![0, 1] ⊔ intRay ![0, -1]

private lemma mem_coordAxis0Cone2D_iff {x : Fin 2 → ℝ} : x ∈ coordAxis0Cone2D ↔ x 1 = 0 := by
  constructor
  · intro hx
    have hle : coordAxis0Cone2D ≤
        PointedCone.ofSubmodule (Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ))) := by
      refine sup_le ?_ ?_
      · exact (PointedCone.hull_le_span ℝ _).trans (Submodule.span_mono fun _ h ↦ by
          rw [Set.mem_singleton_iff.mp h]; ext i; fin_cases i <;> simp)
      · refine Submodule.span_le.mpr fun _ h ↦ ?_
        rw [Set.mem_singleton_iff.mp h]
        have heq : intVecToReal (![-1, 0] : Fin 2 → ℤ) = (-1 : ℝ) • (![1, 0] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> norm_num
        rw [heq]
        exact Submodule.smul_mem _ (-1 : ℝ) (Submodule.subset_span rfl)
    rcases Submodule.mem_span_singleton.mp (hle hx) with ⟨c, rfl⟩
    simp
  · intro hx1
    rcases le_or_gt 0 (x 0) with hpos | hneg
    · refine Submodule.mem_sup_left ?_
      rw [intRay_def, PointedCone.mem_hull_singleton]
      exact ⟨x 0, hpos, by ext i; fin_cases i <;> simp [hx1]⟩
    · refine Submodule.mem_sup_right ?_
      rw [intRay_def, PointedCone.mem_hull_singleton]
      exact ⟨-x 0, by linarith, by ext i; fin_cases i <;> simp [hx1]⟩

private lemma mem_coordAxis1Cone2D_iff {x : Fin 2 → ℝ} : x ∈ coordAxis1Cone2D ↔ x 0 = 0 := by
  constructor
  · intro hx
    have hle : coordAxis1Cone2D ≤
        PointedCone.ofSubmodule (Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ))) := by
      refine sup_le ?_ ?_
      · exact (PointedCone.hull_le_span ℝ _).trans (Submodule.span_mono fun _ h ↦ by
          rw [Set.mem_singleton_iff.mp h]; ext i; fin_cases i <;> simp)
      · refine Submodule.span_le.mpr fun _ h ↦ ?_
        rw [Set.mem_singleton_iff.mp h]
        have heq : intVecToReal (![0, -1] : Fin 2 → ℤ) = (-1 : ℝ) • (![0, 1] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> norm_num
        rw [heq]
        exact Submodule.smul_mem _ (-1 : ℝ) (Submodule.subset_span rfl)
    rcases Submodule.mem_span_singleton.mp (hle hx) with ⟨c, rfl⟩
    simp
  · intro hx0
    rcases le_or_gt 0 (x 1) with hpos | hneg
    · refine Submodule.mem_sup_left ?_
      rw [intRay_def, PointedCone.mem_hull_singleton]
      exact ⟨x 1, hpos, by ext i; fin_cases i <;> simp [hx0]⟩
    · refine Submodule.mem_sup_right ?_
      rw [intRay_def, PointedCone.mem_hull_singleton]
      exact ⟨-x 1, by linarith, by ext i; fin_cases i <;> simp [hx0]⟩

private lemma coneSpan_coordAxis0Cone2D :
    coordAxis0Cone2D.coneSpan = Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)) := by
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hle : coordAxis0Cone2D.coneSpan ≤ Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)) :=
      Submodule.span_le.mpr fun y hy ↦ Submodule.mem_span_singleton.mpr
        ⟨y 0, by ext i; fin_cases i <;> simp [(mem_coordAxis0Cone2D_iff.mp hy)]⟩
    exact Submodule.mem_span_singleton.mp (hle hx)
  · rintro ⟨c, rfl⟩
    exact coordAxis0Cone2D.subset_coneSpan (mem_coordAxis0Cone2D_iff.mpr (by simp))

private lemma coneSpan_coordAxis1Cone2D :
    coordAxis1Cone2D.coneSpan = Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ)) := by
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hle : coordAxis1Cone2D.coneSpan ≤ Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ)) :=
      Submodule.span_le.mpr fun y hy ↦ Submodule.mem_span_singleton.mpr
        ⟨y 1, by ext i; fin_cases i <;> simp [(mem_coordAxis1Cone2D_iff.mp hy)]⟩
    exact Submodule.mem_span_singleton.mp (hle hx)
  · rintro ⟨c, rfl⟩
    exact coordAxis1Cone2D.subset_coneSpan (mem_coordAxis1Cone2D_iff.mpr (by simp))

/-- The coordinate axis cones `coordAxis0Cone2D` and `coordAxis1Cone2D` in $\mathbb{R}^2$ form a
stable cone pair with unit lattice-index multiplicity $m_{\mathbb{Z}} = 1$. -/
theorem isStableConePair_and_coneLatticeIndex_coordAxis2D :
    PaperLib.PointedCone.IsStableConePair coordAxis0Cone2D coordAxis1Cone2D ∧
      PaperLib.PointedCone.coneLatticeIndex coordAxis0Cone2D coordAxis1Cone2D = 1 := by
  refine coneLatticeIndex_eq_one_of_arboreal_spans
    coneSpan_coordAxis0Cone2D coneSpan_coordAxis1Cone2D ?_ ?_ ?_ ?_
  · have hinf0 : coordAxis0Cone2D ⊓ coordAxis1Cone2D = ⊥ :=
      le_bot_iff.mp fun x ⟨hx, hy⟩ ↦ (Submodule.mem_bot ℝ).mpr <| by
        have h1 := mem_coordAxis0Cone2D_iff.mp hx
        have h2 := mem_coordAxis1Cone2D_iff.mp hy
        ext i; fin_cases i <;> simp [h1, h2]
    rw [hinf0, coneSpan_bot]
    refine le_antisymm bot_le fun x ⟨hx1, hx2⟩ ↦ ?_
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx2 with ⟨b, hb⟩
    have ha0 : a = 0 := by have h0 := congrFun hb 0; norm_num at h0; exact h0.symm
    subst ha0
    simp
  · have htop : (Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)) ⊔
        Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ))) = ⊤ :=
      top_unique fun x _ ↦ by
        have hx : x = x 0 • (![1, 0] : Fin 2 → ℝ) + x 1 • (![0, 1] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> simp
        rw [hx]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · have hinf0 : (Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)) ⊓
        Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ))) = ⊥ :=
      le_bot_iff.mp fun x ⟨hx1, hx2⟩ ↦ by
        rcases Submodule.mem_span_singleton.mp hx1 with ⟨a, rfl⟩
        rcases Submodule.mem_span_singleton.mp hx2 with ⟨b, hb⟩
        have ha0 : a = 0 := by have h0 := congrFun hb 0; norm_num at h0; exact h0.symm
        subst ha0
        simp
    have hd1 : Module.finrank ℝ (Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ))) = 1 :=
      finrank_span_singleton fun h ↦ by have h0 := congrFun h 0; norm_num at h0
    have hd2 : Module.finrank ℝ (Submodule.span ℝ ({![0, 1]} : Set (Fin 2 → ℝ))) = 1 :=
      finrank_span_singleton fun h ↦ by have h1 := congrFun h 1; norm_num at h1
    rw [hinf0, finrank_bot, hd1, hd2]
  · intro w
    refine ⟨(w 0 : ℝ) • (![1, 0] : Fin 2 → ℝ),
      Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      (w 1 : ℝ) • (![0, 1] : Fin 2 → ℝ),
      Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp
    · intro i; fin_cases i
      · exact ⟨w 0, by simp⟩
      · exact ⟨0, by simp⟩
    · intro i; fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨w 1, by simp⟩

end UnimodularPlanarWitnesses

end PointedCone
