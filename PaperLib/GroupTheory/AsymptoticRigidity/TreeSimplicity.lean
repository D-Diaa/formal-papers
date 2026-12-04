module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeRigidity
public import PaperLib.GroupTheory.AsymptoticRigidity.BurgerMozesComplex
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Topological Simplicity, Two-Compact Generation, and Dense Factor Projections

This file establishes:
1. Topological simplicity of `AltTreeGroup X` (`3 ≤ Fintype.card X`) via Higman's
   double-commutator identity (`AltTreeGroup.isTopologicallySimple`).
2. Generation of `AltTreeGroup X` by two compact open vertex stabilizers
   (`AltTreeGroup.sup_ballStab_conj_eq_top`).
3. Density propagation for finite-index and nontrivial normal subgroups (`dense_of_finiteIndex`,
   `dense_of_normal`).
4. Density and injectivity of the two factor projections `bmProj₁ f₀` and `bmProj₂ f₀` of
   `burgerMozesAmbient f₀` (and of every finite-index or nontrivial normal subgroup thereof).
-/

@[expose] public section

open scoped Topology commutatorElement

namespace Group.BurgerMozes

/-! ### 1. Disjointness of Separated Tree Branches -/

section BranchGeometry

lemma inBranch_disjoint_of_not_mem {X : Type*} [DecidableEq X] {a b c d : FreeGroup X}
    (hab : (freeCayleyTree X).Adj a b) (hcd : (freeCayleyTree X).Adj c d)
    (hac : a ≠ c) (hnc : ¬ inBranch a b c) (hna : ¬ inBranch c d a) (z : FreeGroup X) :
    ¬ (inBranch a b z ∧ inBranch c d z) := by
  suffices ∀ n (a b : FreeGroup X), wordDist a c = n →
      (freeCayleyTree X).Adj a b → a ≠ c → ¬ inBranch a b c → ¬ inBranch c d a →
      ¬ (inBranch a b z ∧ inBranch c d z) from
    this (wordDist a c) a b rfl hab hac hnc hna
  intro n
  induction n with
  | zero =>
    intro a _ h0 _ hac _ _
    exact absurd (wordDist_eq_zero.mp h0) hac
  | succ k ih =>
    intro a b hdist hab hac hnc hna ⟨hzab, hzcd⟩
    obtain ⟨a', haa', ha'c⟩ := exists_neighbor_dist_sub_one hac.symm
    rw [wordDist_comm c a', wordDist_comm c a] at ha'c
    have hba' : b ≠ a' := by
      rintro rfl
      apply hnc
      rw [inBranch_iff]
      omega
    have hza'a : inBranch a' a z := by
      rcases inBranch_or_symm haa' z with h | h
      · exact absurd ⟨hzab, h⟩ (inBranch_disjoint hab haa' hba')
      · exact h
    by_cases ha'eq : a' = c
    · subst ha'eq
      have hda : d ≠ a := by
        rintro rfl
        exact hna (inBranch_self hcd)
      exact inBranch_disjoint hcd haa'.symm hda ⟨hzcd, hza'a⟩
    · have hna'a_c : ¬ inBranch a' a c := by
        intro hc'
        have haa'_c : inBranch a a' c := by rw [inBranch_iff]; omega
        exact not_inBranch_and_symm ⟨haa'_c, hc'⟩
      have hncd_a' : ¬ inBranch c d a' := by
        intro ha'cd
        have hda : inBranch d c a := (inBranch_or_symm hcd a).resolve_left hna
        have heq := eq_of_inBranch_adj hcd haa'.symm ha'cd hda
        exact hac heq.2
      exact ih a' a (by omega) haa'.symm ha'eq hna'a_c hncd_a' ⟨hza'a, hzcd⟩

lemma inBranch_subset_of_adj_ne {X : Type*} [DecidableEq X] {u v w : FreeGroup X}
    (huv : (freeCayleyTree X).Adj u v) (hvw : (freeCayleyTree X).Adj v w) (huw : u ≠ w)
    {x : FreeGroup X} (hx : inBranch v w x) : inBranch u v x := by
  rcases inBranch_or_symm huv x with h | h
  · exact h
  · exact absurd ⟨h, hx⟩ (inBranch_disjoint huv.symm hvw huw)

end BranchGeometry

/-! ### 2. Topological Simplicity and Two-Compact Generation of `AltTreeGroup` -/

section TopologicalSimplicity

namespace AltTreeGroup

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma altPointStab_apply {c : X × Bool} (τ : altPointStab c) : τ.1.1 c = c := τ.2

lemma branchStab_mono {u v w : FreeGroup X} (huv : (freeCayleyTree X).Adj u v)
    (hvw : (freeCayleyTree X).Adj v w) (huw : u ≠ w) :
    branchStab v w ≤ branchStab u v := by
  intro g hg x hnot
  exact hg x fun hx ↦ hnot (inBranch_subset_of_adj_ne huv hvw huw hx)

lemma branchStab_conj_eq (k : AltTreeGroup X) (u w : FreeGroup X) :
    (branchStab u w).map (MulAut.conj k).toMonoidHom = branchStab (k u) (k w) := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩ x hx
    have hnot : ¬ inBranch u w (k⁻¹ x) := by
      intro h
      have h1 := (inBranch_map k.toIso u w (k⁻¹ x)).mpr h
      rw [k.apply_inv_apply] at h1
      exact hx h1
    change k (a (k⁻¹ x)) = x
    rw [ha (k⁻¹ x) hnot, k.apply_inv_apply]
  · intro hg
    refine ⟨k⁻¹ * g * k, fun x hx ↦ ?_, by change k * (k⁻¹ * g * k) * k⁻¹ = g; group⟩
    have hnot : ¬ inBranch (k u) (k w) (k x) := by
      intro h
      exact hx ((inBranch_map k.toIso u w x).mp h)
    change k⁻¹ (g (k x)) = x
    rw [hg (k x) hnot, k.inv_apply_apply]

/-- A root-branch shift fixing `1` and `u₁ ∈ sphere X 1`, acting as `τ` on `inBranch u₁ 1` and
as `1` on `inBranch 1 u₁`. -/
noncomputable def rootBranchShift (u₁ : FreeGroup X) (hu₁ : FreeGroup.norm u₁ = 1)
    (τ : Equiv.Perm (X × Bool)) (hτ : τ ∈ alternatingGroup (X × Bool))
    (hfix : τ (parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) =
      parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) :
    AltTreeGroup X :=
  ofLocalPerms 1 (by simp)
    (fun x ↦ @ite _ (inBranch u₁ 1 x) (Classical.propDecidable _) τ 1)
    (fun x ↦ by split_ifs <;> [exact hτ; exact Subgroup.one_mem _])
    (fun x hx ↦ by
      have hu₁_ne : u₁ ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega
      have hpar1 : parent u₁ = 1 := by
        have := norm_parent_add_one hu₁_ne
        exact FreeGroup.norm_eq_zero.mp (by omega)
      have hadj1 : (freeCayleyTree X).Adj u₁ 1 := hpar1 ▸ adj_parent hu₁_ne
      by_cases hxu : x = u₁
      · subst x
        have hn : ¬ inBranch u₁ 1 u₁ := not_inBranch_base
        have hy : inBranch u₁ 1 (parent u₁) := hpar1.symm ▸ inBranch_self hadj1
        simp only [hn, hy, ↓reduceIte]
        exact hfix.symm
      · have hiff : inBranch u₁ 1 x ↔ inBranch u₁ 1 (parent x) :=
          inBranch_adj_iff hadj1 (adj_parent hx) (fun ⟨h1, _⟩ ↦ hx h1) (fun ⟨h1, _⟩ ↦ hxu h1)
        by_cases hbx : inBranch u₁ 1 x
        · have hbp : inBranch u₁ 1 (parent x) := hiff.mp hbx
          simp only [hbx, hbp, ↓reduceIte]
        · have hbp : ¬ inBranch u₁ 1 (parent x) := mt hiff.mpr hbx
          simp only [hbx, hbp, ↓reduceIte])

lemma rootBranchShift_one (u₁ : FreeGroup X) (hu₁ : FreeGroup.norm u₁ = 1)
    (τ : Equiv.Perm (X × Bool)) (hτ : τ ∈ alternatingGroup (X × Bool))
    (hfix : τ (parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) =
      parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) :
    rootBranchShift u₁ hu₁ τ hτ hfix 1 = 1 :=
  ofLocalPerms_one _ _ _ _ _

lemma locPerm_rootBranchShift (u₁ : FreeGroup X) (hu₁ : FreeGroup.norm u₁ = 1)
    (τ : Equiv.Perm (X × Bool)) (hτ : τ ∈ alternatingGroup (X × Bool))
    (hfix : τ (parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) =
      parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega))
    (x : FreeGroup X) :
    locPerm (rootBranchShift u₁ hu₁ τ hτ hfix) x =
      @ite _ (inBranch u₁ 1 x) (Classical.propDecidable _) τ 1 :=
  locPerm_ofLocalPerms _ _ _ _ _ x

lemma rootBranchShift_mem_branchStab (u₁ : FreeGroup X) (hu₁ : FreeGroup.norm u₁ = 1)
    (τ : Equiv.Perm (X × Bool)) (hτ : τ ∈ alternatingGroup (X × Bool))
    (hfix : τ (parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) =
      parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) :
    rootBranchShift u₁ hu₁ τ hτ hfix ∈ branchStab u₁ 1 := by
  have hu₁_ne : u₁ ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega
  have hpar1 : parent u₁ = 1 := by
    have := norm_parent_add_one hu₁_ne
    exact FreeGroup.norm_eq_zero.mp (by omega)
  have hadj1 : (freeCayleyTree X).Adj u₁ 1 := hpar1 ▸ adj_parent hu₁_ne
  let g := rootBranchShift u₁ hu₁ τ hτ hfix
  have hg1 : g 1 = 1 := rootBranchShift_one u₁ hu₁ τ hτ hfix
  have hgu₁ : g u₁ = u₁ := by
    have hloc1 : locPerm g 1 = τ := by
      rw [locPerm_rootBranchShift]
      simp only [inBranch_self hadj1, ↓reduceIte]
    have hpc : freeCayleyColor X 1 ⟨u₁, hadj1.symm⟩ = parentColor u₁ hu₁_ne := by
      rw [parentColor_eq_edgeColor_parent]
      exact freeCayleyColor_congr _ _ hpar1.symm rfl
    exact apply_eq_of_freeCayleyColor_eq hadj1.symm hadj1.symm hg1 (by rw [hloc1, hpc, hfix])
  intro x hx
  suffices ∀ n (z : FreeGroup X), FreeGroup.norm z = n → ¬ inBranch u₁ 1 z → g z = z from
    this (FreeGroup.norm x) x rfl hx
  intro n
  induction n with
  | zero =>
    intro z hz _
    rw [FreeGroup.norm_eq_zero.mp hz]
    exact hg1
  | succ k ih =>
    intro z hz hnot
    by_cases hzu : z = u₁
    · subst hzu; exact hgu₁
    · have hzne : z ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hz; omega
      have hiff : inBranch u₁ 1 z ↔ inBranch u₁ 1 (parent z) :=
        inBranch_adj_iff hadj1 (adj_parent hzne) (fun ⟨h1, _⟩ ↦ hzne h1) (fun ⟨h1, _⟩ ↦ hzu h1)
      have hpnot : ¬ inBranch u₁ 1 (parent z) := mt hiff.mpr hnot
      have hpn : FreeGroup.norm (parent z) = k := by have := norm_parent_add_one hzne; omega
      have hgp : g (parent z) = parent z := ih (parent z) hpn hpnot
      have hlocp : locPerm g (parent z) = 1 := by
        rw [locPerm_rootBranchShift]
        simp only [hpnot, ↓reduceIte]
      exact apply_adj_eq_of_locPerm (g₁ := g) (g₂ := 1) (adj_parent hzne).symm hgp
        (by rw [locPerm_one]; exact hlocp)

lemma rootBranchShift_preserves_inBranch (u₁ : FreeGroup X) (hu₁ : FreeGroup.norm u₁ = 1)
    (τ : Equiv.Perm (X × Bool)) (hτ : τ ∈ alternatingGroup (X × Bool))
    (hfix : τ (parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) =
      parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega))
    (x : FreeGroup X) :
    inBranch u₁ 1 (rootBranchShift u₁ hu₁ τ hτ hfix x) ↔ inBranch u₁ 1 x := by
  have hg1 : rootBranchShift u₁ hu₁ τ hτ hfix 1 = 1 := rootBranchShift_one u₁ hu₁ τ hτ hfix
  have hgu₁ : rootBranchShift u₁ hu₁ τ hτ hfix u₁ = u₁ :=
    rootBranchShift_mem_branchStab u₁ hu₁ τ hτ hfix u₁ not_inBranch_base
  have hm := inBranch_map (rootBranchShift u₁ hu₁ τ hτ hfix).toIso u₁ 1 x
  change inBranch (rootBranchShift u₁ hu₁ τ hτ hfix u₁)
    (rootBranchShift u₁ hu₁ τ hτ hfix 1) (rootBranchShift u₁ hu₁ τ hτ hfix x) ↔ _ at hm
  rwa [hgu₁, hg1] at hm

lemma rootBranchShift_commutator (u₁ : FreeGroup X) (hu₁ : FreeGroup.norm u₁ = 1)
    {τ₁ τ₂ : Equiv.Perm (X × Bool)}
    (hτ₁ : τ₁ ∈ alternatingGroup (X × Bool)) (hτ₂ : τ₂ ∈ alternatingGroup (X × Bool))
    (hfix₁ : τ₁ (parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) =
      parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega))
    (hfix₂ : τ₂ (parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) =
      parentColor u₁ (by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega)) :
    rootBranchShift u₁ hu₁ ⁅τ₁, τ₂⁆ (commutator_mem_alternatingGroup hτ₁ hτ₂)
      (by
        have hu₁_ne : u₁ ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega
        change τ₁ (τ₂ (τ₁⁻¹ (τ₂⁻¹ (parentColor u₁ hu₁_ne)))) = parentColor u₁ hu₁_ne
        have hi₁ : τ₁⁻¹ (parentColor u₁ hu₁_ne) = parentColor u₁ hu₁_ne := by
          simpa using congrArg (fun x ↦ τ₁⁻¹ x) hfix₁.symm
        have hi₂ : τ₂⁻¹ (parentColor u₁ hu₁_ne) = parentColor u₁ hu₁_ne := by
          simpa using congrArg (fun x ↦ τ₂⁻¹ x) hfix₂.symm
        rw [hi₂, hi₁, hfix₂, hfix₁]) =
      ⁅rootBranchShift u₁ hu₁ τ₁ hτ₁ hfix₁, rootBranchShift u₁ hu₁ τ₂ hτ₂ hfix₂⁆ := by
  have hu₁_ne : u₁ ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hu₁; omega
  let g₁ := rootBranchShift u₁ hu₁ τ₁ hτ₁ hfix₁
  let g₂ := rootBranchShift u₁ hu₁ τ₂ hτ₂ hfix₂
  have hinv : ∀ (τ : Equiv.Perm (X × Bool)) (hτ : τ ∈ alternatingGroup (X × Bool))
      (hfix : τ (parentColor u₁ hu₁_ne) = parentColor u₁ hu₁_ne),
      (rootBranchShift u₁ hu₁ τ hτ hfix)⁻¹ =
        rootBranchShift u₁ hu₁ τ⁻¹ (inv_mem hτ)
          (by simpa using congrArg (fun x ↦ τ⁻¹ x) hfix.symm) := by
    intro τ hτ hfix
    apply eq_of_one_and_locPerm
    · have h1 := rootBranchShift_one u₁ hu₁ τ hτ hfix
      rw [rootBranchShift_one]
      calc (rootBranchShift u₁ hu₁ τ hτ hfix)⁻¹ 1
          = (rootBranchShift u₁ hu₁ τ hτ hfix)⁻¹ (rootBranchShift u₁ hu₁ τ hτ hfix 1) := by rw [h1]
        _ = 1 := (rootBranchShift u₁ hu₁ τ hτ hfix).inv_apply_apply 1
    · intro x
      rw [locPerm_inv, locPerm_rootBranchShift, locPerm_rootBranchShift]
      have hpres : inBranch u₁ 1 ((rootBranchShift u₁ hu₁ τ hτ hfix)⁻¹ x) ↔ inBranch u₁ 1 x := by
        have h := rootBranchShift_preserves_inBranch u₁ hu₁ τ hτ hfix
          ((rootBranchShift u₁ hu₁ τ hτ hfix)⁻¹ x)
        rw [(rootBranchShift u₁ hu₁ τ hτ hfix).apply_inv_apply] at h
        exact h.symm
      by_cases hb : inBranch u₁ 1 x
      · have hb' : inBranch u₁ 1 ((rootBranchShift u₁ hu₁ τ hτ hfix)⁻¹ x) := hpres.mpr hb
        simp only [hb, hb', ↓reduceIte]
      · have hb' : ¬ inBranch u₁ 1 ((rootBranchShift u₁ hu₁ τ hτ hfix)⁻¹ x) := mt hpres.mp hb
        simp only [hb, hb', ↓reduceIte, inv_one]
  have hg₁_inv := hinv τ₁ hτ₁ hfix₁
  have hg₂_inv := hinv τ₂ hτ₂ hfix₂
  apply eq_of_one_and_locPerm
  · change rootBranchShift u₁ hu₁ ⁅τ₁, τ₂⁆ _ _ 1 = (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) 1
    rw [rootBranchShift_one, mul_apply, mul_apply, mul_apply, hg₂_inv, hg₁_inv,
      rootBranchShift_one, rootBranchShift_one, rootBranchShift_one, rootBranchShift_one]
  · intro x
    change locPerm (rootBranchShift u₁ hu₁ ⁅τ₁, τ₂⁆ _ _) x =
      locPerm (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) x
    rw [locPerm_rootBranchShift, locPerm_mul, locPerm_mul, locPerm_mul,
      hg₁_inv, hg₂_inv, locPerm_rootBranchShift, locPerm_rootBranchShift,
      locPerm_rootBranchShift, locPerm_rootBranchShift,
      rootBranchShift_preserves_inBranch, rootBranchShift_preserves_inBranch,
      rootBranchShift_preserves_inBranch]
    by_cases hb : inBranch u₁ 1 x
    · simp only [hb, ↓reduceIte]; rfl
    · simp only [hb, ↓reduceIte, mul_one]

/-- Helper: `AltTreeGroup X` acts transitively on all directed edges `(p, q)` with `p` even. -/
lemma exists_map_even_edge (hX : 3 ≤ Fintype.card X) {p₁ q₁ p₂ q₂ : FreeGroup X}
    (hp₁ : freeGroupParity X p₁ = 1) (hp₂ : freeGroupParity X p₂ = 1)
    (h₁ : (freeCayleyTree X).Adj p₁ q₁) (h₂ : (freeCayleyTree X).Adj p₂ q₂) :
    ∃ k : AltTreeGroup X, k p₁ = p₂ ∧ k q₁ = q₂ := by
  have h6 := card_prod_bool_ge hX
  have hp₁_inv : freeGroupParity X p₁⁻¹ = 1 := by rw [map_inv, hp₁, inv_one]
  let e₁ := evenTrans p₁⁻¹ hp₁_inv
  let e₂ := evenTrans p₂ hp₂
  have h1' : (freeCayleyTree X).Adj 1 (p₁⁻¹ * q₁) := by
    have h := (e₁.map_adj).mpr h₁
    simpa [e₁, evenTrans_apply] using h
  have h2' : (freeCayleyTree X).Adj 1 (p₂⁻¹ * q₂) := by
    have h := (leftTrans p₂⁻¹).map_adj_iff.mpr h₂
    simpa [leftTrans_apply] using h
  obtain ⟨σ, hσ⟩ := exists_alt_map_one (by omega)
    (freeCayleyColor X 1 ⟨p₁⁻¹ * q₁, h1'⟩) (freeCayleyColor X 1 ⟨p₂⁻¹ * q₂, h2'⟩)
  let r := rootShift σ.1 σ.2
  have hrq : r (p₁⁻¹ * q₁) = p₂⁻¹ * q₂ :=
    apply_eq_of_freeCayleyColor_eq h1' h2' (rootShift_one σ.1 σ.2)
      (by rw [locPerm_rootShift, hσ])
  refine ⟨e₂ * r * e₁, ?_, ?_⟩
  · change p₂ * r (p₁⁻¹ * p₁) = p₂
    rw [inv_mul_cancel, rootShift_one, mul_one]
  · change p₂ * r (p₁⁻¹ * q₁) = q₂
    rw [hrq, mul_inv_cancel_left]

/-- **Topological Simplicity of `AltTreeGroup X`**: for `3 ≤ Fintype.card X`, every closed normal
subgroup of `AltTreeGroup X` is either `⊥` or `⊤`. -/
theorem isTopologicallySimple (hX : 3 ≤ Fintype.card X) {N : Subgroup (AltTreeGroup X)}
    (hclosed : IsClosed (N : Set (AltTreeGroup X))) (hnorm : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  have h6 : 6 ≤ Fintype.card (X × Bool) := card_prod_bool_ge hX
  -- Step 1: Pick `g ∈ N \ {1}`, a vertex `v` moved by `g`, and a branch mapped disjointly.
  have hex_g : ∃ g ∈ N, g ≠ 1 := by
    by_contra hall; push Not at hall
    exact hbot (eq_bot_iff.mpr fun x hx ↦ hall x hx)
  obtain ⟨g, hgN, hg_ne⟩ := hex_g
  have hex_v : ∃ v : FreeGroup X, g v ≠ v := by
    by_contra hall; push Not at hall
    exact hg_ne (AltTreeGroup.ext hall)
  obtain ⟨v, hgv⟩ := hex_v
  have hgvinv : v ≠ g⁻¹ v := fun h ↦ hgv (by
    calc g v = g (g⁻¹ v) := congrArg g h
      _ = v := g.apply_inv_apply v)
  obtain ⟨u₁, hvu₁, hu₁_d⟩ := exists_neighbor_dist_sub_one hgv
  rw [wordDist_comm (g v) u₁, wordDist_comm (g v) v] at hu₁_d
  obtain ⟨u₂, hvu₂, hu₂_d⟩ := exists_neighbor_dist_sub_one hgvinv.symm
  rw [wordDist_comm (g⁻¹ v) u₂, wordDist_comm (g⁻¹ v) v] at hu₂_d
  have hcard2 : ({freeCayleyColor X v ⟨u₁, hvu₁⟩,
      freeCayleyColor X v ⟨u₂, hvu₂⟩} : Finset (X × Bool)).card < Fintype.card (X × Bool) := by
    have hle : ({freeCayleyColor X v ⟨u₁, hvu₁⟩,
        freeCayleyColor X v ⟨u₂, hvu₂⟩} : Finset (X × Bool)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨cb, hcb⟩ := exists_not_mem_finset_of_card_lt hcard2
  let b := ((freeCayleyColor X v).symm cb).1
  have hvb : (freeCayleyTree X).Adj v b := ((freeCayleyColor X v).symm cb).2
  have hcb_eq : freeCayleyColor X v ⟨b, hvb⟩ = cb := (freeCayleyColor X v).apply_symm_apply cb
  have hbu₁ : b ≠ u₁ := fun h ↦ hcb (by rw [← hcb_eq]; simp [h])
  have hbu₂ : b ≠ u₂ := fun h ↦ hcb (by rw [← hcb_eq]; simp [h])
  have hdisj : ∀ x, inBranch v b x → ¬ inBranch v b (g x) := by
    intro x hx hgx
    have hgx' : inBranch (g v) (g b) (g x) := (inBranch_map g.toIso v b x).mpr hx
    have hnc : ¬ inBranch v b (g v) := fun hc ↦
      inBranch_disjoint hvb hvu₁ hbu₁ ⟨hc, by rw [inBranch_iff]; omega⟩
    have hna : ¬ inBranch (g v) (g b) v := by
      intro ha
      have ha' : inBranch v b (g⁻¹ v) := by
        have h := (inBranch_map g.toIso v b (g⁻¹ v)).mp
        rw [g.apply_inv_apply] at h
        exact h ha
      exact inBranch_disjoint hvb hvu₂ hbu₂ ⟨ha', by rw [inBranch_iff]; omega⟩
    exact inBranch_disjoint_of_not_mem hvb ((g.map_adj).mpr hvb) hgv.symm hnc hna (g x) ⟨hgx, hgx'⟩
  -- Step 2: By Higman's double-commutator identity, `⁅a, c⁆ ∈ N` for all `a, c ∈ branchStab v b`.
  have hcomm_vb : ∀ a ∈ branchStab v b, ∀ c ∈ branchStab v b, ⁅a, c⁆ ∈ N := by
    intro a ha c hc
    rw [← higman_double_commutator hdisj ha hc]
    have hag : ⁅a, g⁆ ∈ N := by
      change a * g * a⁻¹ * g⁻¹ ∈ N
      exact N.mul_mem (hnorm.conj_mem g hgN a) (N.inv_mem hgN)
    change ⁅a, g⁆ * c * ⁅a, g⁆⁻¹ * c⁻¹ ∈ N
    have h1 : c * ⁅a, g⁆⁻¹ * c⁻¹ ∈ N := hnorm.conj_mem _ (N.inv_mem hag) c
    have heq : ⁅a, g⁆ * c * ⁅a, g⁆⁻¹ * c⁻¹ = ⁅a, g⁆ * (c * ⁅a, g⁆⁻¹ * c⁻¹) := by group
    rw [heq]; exact N.mul_mem hag h1
  -- Pass to an edge `(v', b')` with `freeGroupParity X v' = 1`, then transport to ALL even edges.
  have hcomm_even_edge : ∀ p q : FreeGroup X, freeGroupParity X p = 1 →
      (freeCayleyTree X).Adj p q → ∀ a ∈ branchStab p q, ∀ c ∈ branchStab p q, ⁅a, c⁆ ∈ N := by
    have hex_even : ∃ v' b' : FreeGroup X, freeGroupParity X v' = 1 ∧
        (freeCayleyTree X).Adj v' b' ∧ branchStab v' b' ≤ branchStab v b := by
      by_cases hpv : freeGroupParity X v = 1
      · exact ⟨v, b, hpv, hvb, le_rfl⟩
      · have hpb : freeGroupParity X b = 1 := by
          have hd := wordDist_adj_diff_one hvb 1
          rw [wordDist_one_right, wordDist_one_right] at hd
          rw [freeGroupParity_eq_one_iff_even_norm]
          rw [← ne_eq, freeGroupParity_ne_one_iff_odd_norm] at hpv
          rcases hpv with ⟨k, hk⟩
          rcases hd with h | h
          · exact ⟨k + 1, by omega⟩
          · exact ⟨k, by omega⟩
        have hcard1 : ({freeCayleyColor X b ⟨v, hvb.symm⟩} : Finset (X × Bool)).card <
            Fintype.card (X × Bool) := by simp; omega
        obtain ⟨c', hc'⟩ := exists_not_mem_finset_of_card_lt hcard1
        let b' := ((freeCayleyColor X b).symm c').1
        have hbb' : (freeCayleyTree X).Adj b b' := ((freeCayleyColor X b).symm c').2
        have hvb' : v ≠ b' := fun h ↦ hc' (by
          rw [Finset.mem_singleton, ← (freeCayleyColor X b).apply_symm_apply c']
          congr 1; exact Subtype.ext h.symm)
        exact ⟨b, b', hpb, hbb', branchStab_mono hvb hbb' hvb'⟩
    obtain ⟨v', b', hpv', hv'b', hle⟩ := hex_even
    intro p q hpp hpq a ha c hc
    obtain ⟨k, hkp, hkq⟩ := exists_map_even_edge hX hpv' hpp hv'b' hpq
    have ha' : k⁻¹ * a * k ∈ branchStab v' b' := by
      have hm : a ∈ (branchStab v' b').map (MulAut.conj k).toMonoidHom := by
        rw [branchStab_conj_eq, hkp, hkq]; exact ha
      rcases hm with ⟨a₀, ha₀, rfl⟩
      change k⁻¹ * (k * a₀ * k⁻¹) * k ∈ branchStab v' b'
      have heq : k⁻¹ * (k * a₀ * k⁻¹) * k = a₀ := by group
      rw [heq]; exact ha₀
    have hc' : k⁻¹ * c * k ∈ branchStab v' b' := by
      have hm : c ∈ (branchStab v' b').map (MulAut.conj k).toMonoidHom := by
        rw [branchStab_conj_eq, hkp, hkq]; exact hc
      rcases hm with ⟨c₀, hc₀, rfl⟩
      change k⁻¹ * (k * c₀ * k⁻¹) * k ∈ branchStab v' b'
      have heq : k⁻¹ * (k * c₀ * k⁻¹) * k = c₀ := by group
      rw [heq]; exact hc₀
    have hcomm' : ⁅k⁻¹ * a * k, k⁻¹ * c * k⁆ ∈ N := hcomm_vb _ (hle ha') _ (hle hc')
    have hconj := hnorm.conj_mem _ hcomm' k
    have heq : k * ⁅k⁻¹ * a * k, k⁻¹ * c * k⁆ * k⁻¹ = ⁅a, c⁆ := by
      change k * ((k⁻¹ * a * k) * (k⁻¹ * c * k) * (k⁻¹ * a * k)⁻¹ * (k⁻¹ * c * k)⁻¹) * k⁻¹ =
        a * c * a⁻¹ * c⁻¹
      group
    rw [← heq]; exact hconj
  -- Step 3: All `branchShift u hu τ` (`u ≠ 1`) belong to `N`.
  have hbranchShift_mem : ∀ (u : FreeGroup X) (hu : u ≠ 1)
      (τ : altPointStab (parentColor u hu)),
      branchShift u hu τ.1.1 τ.1.2 (altPointStab_apply τ) ∈ N := by
    intro u hu
    let S : Subgroup (altPointStab (parentColor u hu)) :=
      { carrier := {τ | branchShift u hu τ.1.1 τ.1.2 (altPointStab_apply τ) ∈ N}
        one_mem' := by
          have heq : branchShift u hu 1 (Subgroup.one_mem _) (Equiv.Perm.one_apply _) = 1 := by
            apply eq_of_one_and_locPerm
            · exact branchShift_one hu _ _
            · intro x; rw [locPerm_branchShift, locPerm_one]; split_ifs <;> rfl
          change branchShift u hu 1 (Subgroup.one_mem _) (Equiv.Perm.one_apply _) ∈ N
          rw [heq]; exact N.one_mem
        mul_mem' := fun {a b} ha hb ↦ by
          change branchShift u hu (a.1.1 * b.1.1) (Subgroup.mul_mem _ a.1.2 b.1.2)
            (altPointStab_apply (a * b)) ∈ N
          rw [branchShift_mul hu a.1.2 (altPointStab_apply a) b.1.2 (altPointStab_apply b)]
          exact N.mul_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          change branchShift u hu a.1.1⁻¹ (inv_mem a.1.2) (altPointStab_apply a⁻¹) ∈ N
          rw [branchShift_inv hu a.1.2 (altPointStab_apply a)]
          exact N.inv_mem ha }
    have hS_top : S = ⊤ := by
      apply altPointStab_eq_top_of_commutators h6 (parentColor u hu)
      intro a b
      change branchShift u hu ⁅a.1.1, b.1.1⁆ (commutator_mem_alternatingGroup a.1.2 b.1.2)
        (altPointStab_apply ⁅a, b⁆) ∈ N
      rw [branchShift_commutator hu a.1.2 (altPointStab_apply a) b.1.2 (altPointStab_apply b)]
      by_cases hpar_ev : freeGroupParity X (parent u) = 1
      · exact hcomm_even_edge (parent u) u hpar_ev (adj_parent hu).symm
          _ (branchShift_mem_branchStab hu a.1.2 (altPointStab_apply a))
          _ (branchShift_mem_branchStab hu b.1.2 (altPointStab_apply b))
      · have hpne : parent u ≠ 1 := fun h0 ↦ hpar_ev (by rw [h0, map_one])
        have hpp_ev : freeGroupParity X (parent (parent u)) = 1 := by
          have hd := wordDist_adj_diff_one (adj_parent hpne) 1
          rw [wordDist_one_right, wordDist_one_right] at hd
          rw [freeGroupParity_eq_one_iff_even_norm]
          rw [← ne_eq, freeGroupParity_ne_one_iff_odd_norm] at hpar_ev
          rcases hpar_ev with ⟨k, hk⟩
          rcases hd with h | h
          · exact ⟨k + 1, by omega⟩
          · exact ⟨k, by omega⟩
        have hpp_ne_u : parent (parent u) ≠ u := by
          intro h0
          have h1 := norm_parent_add_one hu
          have h2 := norm_parent_add_one hpne
          rw [h0] at h2; omega
        have hsub : branchStab (parent u) u ≤ branchStab (parent (parent u)) (parent u) :=
          branchStab_mono (adj_parent hpne).symm (adj_parent hu).symm hpp_ne_u
        exact hcomm_even_edge (parent (parent u)) (parent u) hpp_ev (adj_parent hpne).symm
          _ (hsub (branchShift_mem_branchStab hu a.1.2 (altPointStab_apply a)))
          _ (hsub (branchShift_mem_branchStab hu b.1.2 (altPointStab_apply b)))
    intro τ
    have hmem : τ ∈ S := by rw [hS_top]; trivial
    exact hmem
  -- Step 4: `N ⊓ ballStab X 0` surjects onto `alternatingGroup (X × Bool)` at `1`.
  have hloc_N : ∀ σ : alternatingGroup (X × Bool),
      ∃ h ∈ N ⊓ ballStab X 0, locPerm h 1 = σ.1 := by
    let Im : Subgroup (alternatingGroup (X × Bool)) :=
      { carrier := {σ | ∃ h ∈ N ⊓ ballStab X 0, locPerm h 1 = σ.1}
        one_mem' := ⟨1, ⟨N.one_mem, Subgroup.one_mem _⟩, locPerm_one 1⟩
        mul_mem' := by
          rintro σ₁ σ₂ ⟨h₁, hh₁, hl₁⟩ ⟨h₂, hh₂, hl₂⟩
          refine ⟨h₁ * h₂, ⟨N.mul_mem hh₁.1 hh₂.1, Subgroup.mul_mem _ hh₁.2 hh₂.2⟩, ?_⟩
          rw [locPerm_mul, mem_ballStab_zero_iff.mp hh₂.2, hl₁, hl₂]; rfl
        inv_mem' := by
          rintro σ ⟨h, hh, hl⟩
          refine ⟨h⁻¹, ⟨N.inv_mem hh.1, (ballStab X 0).inv_mem hh.2⟩, ?_⟩
          rw [locPerm_inv, mem_ballStab_zero_iff.mp ((ballStab X 0).inv_mem hh.2), hl]; rfl }
    have hIm_top : Im = ⊤ := by
      rw [eq_top_iff, ← iSup_altPointStab_eq_top (by omega : 4 ≤ Fintype.card (X × Bool)),
        iSup_le_iff]
      intro c
      let u₁ := ((freeCayleyColor X 1).symm c).1
      have hadj1 : (freeCayleyTree X).Adj 1 u₁ := ((freeCayleyColor X 1).symm c).2
      have hu₁_norm : FreeGroup.norm u₁ = 1 :=
        wordDist_one_left u₁ ▸ wordDist_eq_one_iff_adj.mpr hadj1
      have hu₁_ne : u₁ ≠ 1 := by intro h; rw [h, FreeGroup.norm_one] at hu₁_norm; omega
      have hpar1 : parent u₁ = 1 := by
        have := norm_parent_add_one hu₁_ne; exact FreeGroup.norm_eq_zero.mp (by omega)
      have hpc_eq : parentColor u₁ hu₁_ne = c := by
        rw [parentColor_eq_edgeColor_parent]
        have h1 : freeCayleyColor X (parent u₁) ⟨u₁, (adj_parent hu₁_ne).symm⟩ =
            freeCayleyColor X 1 ⟨u₁, hadj1⟩ := by
          exact freeCayleyColor_congr _ _ hpar1 rfl
        rw [h1]
        exact (freeCayleyColor X 1).apply_symm_apply c
      -- Pick a child `z` of `u₁` (`freeGroupParity X z = 1`) for `branchStab` inclusion.
      have hcard1 : ({freeCayleyColor X u₁ ⟨1, hadj1.symm⟩} : Finset (X × Bool)).card <
          Fintype.card (X × Bool) := by simp; omega
      obtain ⟨cz, hcz⟩ := exists_not_mem_finset_of_card_lt hcard1
      let z := ((freeCayleyColor X u₁).symm cz).1
      have hu₁z : (freeCayleyTree X).Adj u₁ z := ((freeCayleyColor X u₁).symm cz).2
      have hz_ne1 : z ≠ 1 := fun h ↦ hcz (by
        rw [Finset.mem_singleton, ← (freeCayleyColor X u₁).apply_symm_apply cz]
        congr 1; exact Subtype.ext h)
      have hz_ev : freeGroupParity X z = 1 := by
        have hd := wordDist_adj_diff_one hu₁z 1
        rw [wordDist_one_right, wordDist_one_right, hu₁_norm] at hd
        rw [freeGroupParity_eq_one_iff_even_norm]
        rcases hd with h | h
        · exact ⟨1, by omega⟩
        · exact ⟨0, by omega⟩
      have hsub : branchStab u₁ 1 ≤ branchStab z u₁ :=
        branchStab_mono hu₁z.symm hadj1.symm hz_ne1
      -- Prove every commutator of `altPointStab (parentColor u₁ hu₁_ne)` lies in `Im`.
      let S : Subgroup (altPointStab (parentColor u₁ hu₁_ne)) :=
        { carrier := {τ | rootBranchShift u₁ hu₁_norm τ.1.1 τ.1.2 (altPointStab_apply τ) ∈ N}
          one_mem' := by
            have heq : rootBranchShift u₁ hu₁_norm 1 (Subgroup.one_mem _)
                (Equiv.Perm.one_apply _) = 1 := by
              apply eq_of_one_and_locPerm
              · exact rootBranchShift_one u₁ hu₁_norm _ _ _
              · intro x; rw [locPerm_rootBranchShift, locPerm_one]; split_ifs <;> rfl
            change rootBranchShift u₁ hu₁_norm 1 (Subgroup.one_mem _) (Equiv.Perm.one_apply _) ∈ N
            rw [heq]; exact N.one_mem
          mul_mem' := fun {a b} ha hb ↦ by
            have hmul : rootBranchShift u₁ hu₁_norm (a.1.1 * b.1.1)
                (Subgroup.mul_mem _ a.1.2 b.1.2) (altPointStab_apply (a * b)) =
                rootBranchShift u₁ hu₁_norm a.1.1 a.1.2 (altPointStab_apply a) *
                rootBranchShift u₁ hu₁_norm b.1.1 b.1.2 (altPointStab_apply b) := by
              apply eq_of_one_and_locPerm
              · rw [mul_apply, rootBranchShift_one, rootBranchShift_one, rootBranchShift_one]
              · intro x
                rw [locPerm_mul, locPerm_rootBranchShift, locPerm_rootBranchShift,
                  locPerm_rootBranchShift, rootBranchShift_preserves_inBranch]
                by_cases hb' : inBranch u₁ 1 x <;> simp only [hb', ↓reduceIte, mul_one]
            change rootBranchShift u₁ hu₁_norm (a.1.1 * b.1.1)
              (Subgroup.mul_mem _ a.1.2 b.1.2) (altPointStab_apply (a * b)) ∈ N
            rw [hmul]; exact N.mul_mem ha hb
          inv_mem' := fun {a} ha ↦ by
            have hinv' : (rootBranchShift u₁ hu₁_norm a.1.1 a.1.2 (altPointStab_apply a))⁻¹ =
                rootBranchShift u₁ hu₁_norm a.1.1⁻¹ (inv_mem a.1.2) (altPointStab_apply a⁻¹) := by
              apply eq_of_one_and_locPerm
              · rw [rootBranchShift_one]
                have h1 := rootBranchShift_one u₁ hu₁_norm a.1.1 a.1.2 (altPointStab_apply a)
                calc (rootBranchShift u₁ hu₁_norm a.1.1 a.1.2 (altPointStab_apply a))⁻¹ 1
                    = (rootBranchShift u₁ hu₁_norm a.1.1 a.1.2 (altPointStab_apply a))⁻¹
                        (rootBranchShift u₁ hu₁_norm a.1.1 a.1.2 (altPointStab_apply a) 1) := by
                          rw [h1]
                  _ = 1 := (rootBranchShift u₁ hu₁_norm a.1.1 a.1.2
                      (altPointStab_apply a)).inv_apply_apply 1
              · intro x
                rw [locPerm_inv, locPerm_rootBranchShift, locPerm_rootBranchShift]
                have hpres : inBranch u₁ 1
                    ((rootBranchShift u₁ hu₁_norm a.1.1 a.1.2 (altPointStab_apply a))⁻¹ x) ↔
                    inBranch u₁ 1 x := by
                  have h := rootBranchShift_preserves_inBranch u₁ hu₁_norm a.1.1 a.1.2
                    (altPointStab_apply a)
                    ((rootBranchShift u₁ hu₁_norm a.1.1 a.1.2 (altPointStab_apply a))⁻¹ x)
                  rw [(rootBranchShift u₁ hu₁_norm a.1.1 a.1.2
                    (altPointStab_apply a)).apply_inv_apply] at h
                  exact h.symm
                by_cases hb' : inBranch u₁ 1 x
                · have hb'' := hpres.mpr hb'; simp only [hb', hb'', ↓reduceIte]
                · have hb'' := mt hpres.mp hb'; simp only [hb', hb'', ↓reduceIte, inv_one]
            change rootBranchShift u₁ hu₁_norm a.1.1⁻¹ (inv_mem a.1.2)
              (altPointStab_apply a⁻¹) ∈ N
            rw [← hinv']; exact N.inv_mem ha }
      have hS_top : S = ⊤ := by
        apply altPointStab_eq_top_of_commutators h6 (parentColor u₁ hu₁_ne)
        intro a b
        change rootBranchShift u₁ hu₁_norm ⁅a.1.1, b.1.1⁆
          (commutator_mem_alternatingGroup a.1.2 b.1.2) (altPointStab_apply ⁅a, b⁆) ∈ N
        rw [rootBranchShift_commutator u₁ hu₁_norm a.1.2 b.1.2
          (altPointStab_apply a) (altPointStab_apply b)]
        exact hcomm_even_edge z u₁ hz_ev hu₁z.symm
          _ (hsub (rootBranchShift_mem_branchStab u₁ hu₁_norm a.1.1 a.1.2 (altPointStab_apply a)))
          _ (hsub (rootBranchShift_mem_branchStab u₁ hu₁_norm b.1.1 b.1.2 (altPointStab_apply b)))
      intro σ hσ
      let τ : altPointStab (parentColor u₁ hu₁_ne) := ⟨σ, hpc_eq.symm ▸ hσ⟩
      have hmemN : rootBranchShift u₁ hu₁_norm τ.1.1 τ.1.2 (altPointStab_apply τ) ∈ N := by
        have h : τ ∈ S := by rw [hS_top]; trivial
        exact h
      refine ⟨rootBranchShift u₁ hu₁_norm τ.1.1 τ.1.2 (altPointStab_apply τ),
        ⟨hmemN, mem_ballStab_zero_iff.mpr (rootBranchShift_one u₁ hu₁_norm _ _ _)⟩, ?_⟩
      rw [locPerm_rootBranchShift]
      simp only [inBranch_self hadj1.symm, ↓reduceIte]; rfl
    intro σ
    have hmem : σ ∈ Im := by rw [hIm_top]; trivial
    exact hmem
  -- Step 5: Approximate every `f ∈ ballStab X 0` on every `ball X r`, so `ballStab X 0 ≤ N`.
  have hball0_le_N : ballStab X 0 ≤ N := by
    intro f hf
    have happrox : ∀ r : ℕ, ∃ h ∈ N ⊓ ballStab X 0, ∀ u ∈ ball X r, h u = f u := by
      intro r
      induction r with
      | zero =>
        refine ⟨1, ⟨N.one_mem, Subgroup.one_mem _⟩, fun u hu ↦ ?_⟩
        rw [ball_zero, Finset.mem_singleton] at hu
        subst hu
        exact (mem_ballStab_zero_iff.mp hf).symm
      | succ k ihk =>
        obtain ⟨h₀, hh₀, hh₀_eq⟩ := ihk
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨h, hh, hhloc⟩ := hloc_N ⟨locPerm f 1, f.locPerm_mem 1⟩
          refine ⟨h, hh, eq_on_ball_succ_of_locPerm
            ((mem_ballStab_zero_iff.mp hh.2).trans (mem_ballStab_zero_iff.mp hf).symm)
            fun u hu ↦ ?_⟩
          rw [ball_zero, Finset.mem_singleton] at hu; subst hu; exact hhloc
        · have hk1 : 1 ≤ k := by omega
          let d := h₀⁻¹ * f
          have hd_ball : d ∈ ballStab X k := mem_ballStab_iff.mpr fun u hu ↦ by
            change h₀⁻¹ (f u) = u
            rw [← hh₀_eq u hu, h₀.inv_apply_apply]
          -- Multiply `branchShift u (locPerm d u)` over `u ∈ sphere X k`.
          have hprod : ∀ S : Finset (sphere X k),
              ∃ b ∈ N ⊓ ballStab X k,
                (∀ u : sphere X k, u ∈ S → locPerm b u.1 = locPerm d u.1) ∧
                (∀ u : sphere X k, u ∉ S → locPerm b u.1 = 1) := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              exact ⟨1, ⟨N.one_mem, Subgroup.one_mem _⟩,
                fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ _ ↦ locPerm_one _⟩
            | @insert u S hu ihS =>
              obtain ⟨b₀, hb₀, hb₀_in, hb₀_out⟩ := ihS
              have hune := ne_one_of_mem_sphere hk1 u.2
              let τu : altPointStab (parentColor u.1 hune) :=
                ⟨⟨locPerm d u.1, d.locPerm_mem u.1⟩, locPerm_mem_altPointStab hk1 hd_ball u.2⟩
              let bu := branchShift u.1 hune τu.1.1 τu.1.2 (altPointStab_apply τu)
              have hbu_N : bu ∈ N := hbranchShift_mem u.1 hune τu
              have hbu_ball : bu ∈ ballStab X k := by
                have h := branchShift_mem_ballStab hune τu.1.2 (altPointStab_apply τu)
                rwa [mem_sphere_iff.mp u.2] at h
              refine ⟨bu * b₀, ⟨N.mul_mem hbu_N hb₀.1, Subgroup.mul_mem _ hbu_ball hb₀.2⟩,
                fun z hz ↦ ?_, fun z hz ↦ ?_⟩
              · have hbz : b₀ z.1 = z.1 :=
                  mem_ballStab_iff.mp hb₀.2 z.1 (mem_ball_iff.mpr (mem_sphere_iff.mp z.2).le)
                rw [locPerm_mul, hbz]
                dsimp only [bu]
                rw [locPerm_branchShift]
                rcases Finset.mem_insert.mp hz with rfl | hzS
                · simp only [inBranch_self (adj_parent hune).symm, ↓reduceIte,
                    hb₀_out z hu, mul_one]
                  rfl
                · have hne : z.1 ≠ u.1 := fun h0 ↦ hu (Subtype.ext h0 ▸ hzS)
                  have hnot : ¬ inBranch (parent u.1) u.1 z.1 := by
                    intro hbr
                    have := (inBranch_parent_eq_iff hune
                      ((mem_sphere_iff.mp z.2).trans (mem_sphere_iff.mp u.2).symm)).mp hbr
                    exact hne this
                  simp only [hnot, ↓reduceIte, one_mul, hb₀_in z hzS]
              · have hbz : b₀ z.1 = z.1 :=
                  mem_ballStab_iff.mp hb₀.2 z.1 (mem_ball_iff.mpr (mem_sphere_iff.mp z.2).le)
                have hne : z.1 ≠ u.1 :=
                  fun h0 ↦ hz (Finset.mem_insert.mpr (Or.inl (Subtype.ext h0)))
                have hzS : z ∉ S := fun h0 ↦ hz (Finset.mem_insert_of_mem h0)
                have hnot : ¬ inBranch (parent u.1) u.1 z.1 := by
                  intro hbr
                  have := (inBranch_parent_eq_iff hune
                    ((mem_sphere_iff.mp z.2).trans (mem_sphere_iff.mp u.2).symm)).mp hbr
                  exact hne this
                rw [locPerm_mul, hbz]
                dsimp only [bu]
                rw [locPerm_branchShift]
                simp only [hnot, ↓reduceIte, hb₀_out z hzS, mul_one]
          obtain ⟨b, hb, hb_eq, _⟩ := hprod Finset.univ
          have hbd_ball : b⁻¹ * d ∈ ballStab X (k + 1) := by
            rw [mem_ballStab_succ_iff]
            refine ⟨Subgroup.mul_mem _ (inv_mem hb.2) hd_ball, fun u hu ↦ ?_⟩
            have hdu : d u = u :=
              mem_ballStab_iff.mp hd_ball u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
            have hbu : b⁻¹ u = u :=
              mem_ballStab_iff.mp (inv_mem hb.2) u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
            rw [locPerm_mul, hdu, locPerm_inv, hbu,
              hb_eq ⟨u, hu⟩ (Finset.mem_univ _), inv_mul_cancel]
          refine ⟨h₀ * b, ⟨N.mul_mem hh₀.1 hb.1,
              Subgroup.mul_mem _ hh₀.2 (ballStab_antitone (Nat.zero_le k) hb.2)⟩, fun u hu ↦ ?_⟩
          have h1 : (b⁻¹ * (h₀⁻¹ * f)) u = u := mem_ballStab_iff.mp hbd_ball u hu
          have h2 : (h₀ * b) ((b⁻¹ * (h₀⁻¹ * f)) u) = (h₀ * b) u := congrArg (h₀ * b) h1
          have h3 : (h₀ * b) * (b⁻¹ * (h₀⁻¹ * f)) = f := by group
          rw [← mul_apply, h3] at h2
          exact h2.symm
    have hcl : f ∈ closure (N : Set (AltTreeGroup X)) := by
      rw [mem_closure_iff_ball]
      intro r
      obtain ⟨h, hh, hheq⟩ := happrox r
      exact ⟨h, hh.1, hheq⟩
    rwa [hclosed.closure_eq] at hcl
  -- Step 6: `N` acts transitively on `sphere X 2`, hence on all even vertices, so `N = ⊤`.
  have htrans2 : ∀ w : FreeGroup X, FreeGroup.norm w = 2 → ∃ h ∈ N, h 1 = w := by
    intro w hwn
    have hwne : w ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hwn; omega
    let u := parent w
    have hun : FreeGroup.norm u = 1 := by have := norm_parent_add_one hwne; dsimp only [u]; omega
    have hune : u ≠ 1 := by intro h; rw [h, FreeGroup.norm_one] at hun; omega
    have hpar_u : parent u = 1 := by
      have := norm_parent_add_one hune; exact FreeGroup.norm_eq_zero.mp (by omega)
    have hadj_u1 : (freeCayleyTree X).Adj u 1 := hpar_u ▸ adj_parent hune
    have hadj_uw : (freeCayleyTree X).Adj u w := (adj_parent hwne).symm
    have hcard2 : ({freeCayleyColor X u ⟨1, hadj_u1⟩,
        freeCayleyColor X u ⟨w, hadj_uw⟩} : Finset (X × Bool)).card <
        Fintype.card (X × Bool) := by
      have hle : ({freeCayleyColor X u ⟨1, hadj_u1⟩,
          freeCayleyColor X u ⟨w, hadj_uw⟩} : Finset (X × Bool)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨cz, hcz⟩ := exists_not_mem_finset_of_card_lt hcard2
    let z := ((freeCayleyColor X u).symm cz).1
    have hadj_uz : (freeCayleyTree X).Adj u z := ((freeCayleyColor X u).symm cz).2
    have hcz_eq : freeCayleyColor X u ⟨z, hadj_uz⟩ = cz :=
      (freeCayleyColor X u).apply_symm_apply cz
    have hz_ne1 : z ≠ 1 := fun h ↦ hcz (by rw [← hcz_eq]; simp [h])
    have hz_new : z ≠ w := fun h ↦ hcz (by rw [← hcz_eq]; simp [h])
    have hz_norm : FreeGroup.norm z = 2 := by
      have hd := wordDist_adj_diff_one hadj_uz 1
      rw [wordDist_one_right, wordDist_one_right, hun] at hd
      rcases hd with h | h
      · exact h
      · exfalso; exact hz_ne1 (FreeGroup.norm_eq_zero.mp (by omega))
    have hz_ev : freeGroupParity X z = 1 := by
      rw [freeGroupParity_eq_one_iff_even_norm, hz_norm]; exact ⟨1, rfl⟩
    -- Build `h₀ ∈ ballStab X 0` mapping `z⁻¹ * 1 ↦ z⁻¹ * w`, then conjugate by `evenTrans z`.
    let e := evenTrans z hz_ev
    have hz_inv_ev : freeGroupParity X z⁻¹ = 1 := by rw [map_inv, hz_ev, inv_one]
    have hu'_norm : FreeGroup.norm (z⁻¹ * u) = 1 := by
      rw [← wordDist_one_left, ← wordDist_mul_left z, mul_one, mul_inv_cancel_left,
        wordDist_eq_one_iff_adj]
      exact hadj_uz.symm
    have hu'_ne : z⁻¹ * u ≠ 1 := by intro h; rw [h, FreeGroup.norm_one] at hu'_norm; omega
    have hpar_u' : parent (z⁻¹ * u) = 1 := by
      have := norm_parent_add_one hu'_ne; exact FreeGroup.norm_eq_zero.mp (by omega)
    have hadj_u'1 : (freeCayleyTree X).Adj (z⁻¹ * u) (z⁻¹ * 1) := by
      have h := (leftTrans z⁻¹).map_adj_iff.mpr hadj_u1
      simpa [leftTrans_apply] using h
    have hadj_u'w : (freeCayleyTree X).Adj (z⁻¹ * u) (z⁻¹ * w) := by
      have h := (leftTrans z⁻¹).map_adj_iff.mpr hadj_uw
      simpa [leftTrans_apply] using h
    have hc1_ne : freeCayleyColor X (z⁻¹ * u) ⟨z⁻¹ * 1, hadj_u'1⟩ ≠
        parentColor (z⁻¹ * u) hu'_ne := by
      intro h0
      rw [parentColor_def] at h0
      have heq : z⁻¹ * 1 = parent (z⁻¹ * u) :=
        congrArg Subtype.val ((freeCayleyColor X (z⁻¹ * u)).injective h0)
      rw [hpar_u', mul_one] at heq
      exact hz_ne1 (inv_eq_one.mp heq)
    have hc2_ne : freeCayleyColor X (z⁻¹ * u) ⟨z⁻¹ * w, hadj_u'w⟩ ≠
        parentColor (z⁻¹ * u) hu'_ne := by
      intro h0
      rw [parentColor_def] at h0
      have heq : z⁻¹ * w = parent (z⁻¹ * u) :=
        congrArg Subtype.val ((freeCayleyColor X (z⁻¹ * u)).injective h0)
      rw [hpar_u'] at heq
      exact hz_new (inv_mul_eq_one.mp heq)
    obtain ⟨τ, hτ⟩ := exists_altPointStab_map (by omega) hc1_ne hc2_ne
    let b₀ := branchShift (z⁻¹ * u) hu'_ne τ.1.1 τ.1.2 (altPointStab_apply τ)
    have hb₀_mem : b₀ ∈ ballStab X 0 :=
      mem_ballStab_zero_iff.mpr (branchShift_one hu'_ne τ.1.2 (altPointStab_apply τ))
    have hb₀_u' : b₀ (z⁻¹ * u) = z⁻¹ * u :=
      branchShift_apply_self hu'_ne τ.1.2 (altPointStab_apply τ)
    have hb₀_loc : locPerm b₀ (z⁻¹ * u) = τ.1.1 := by
      dsimp only [b₀]
      rw [locPerm_branchShift]
      simp only [inBranch_self (adj_parent hu'_ne).symm, ↓reduceIte]
    have hb₀_map : b₀ (z⁻¹ * 1) = z⁻¹ * w :=
      apply_eq_of_freeCayleyColor_eq hadj_u'1 hadj_u'w hb₀_u' (by rw [hb₀_loc, hτ])
    refine ⟨e * b₀ * e⁻¹, hnorm.conj_mem b₀ (hball0_le_N hb₀_mem) e, ?_⟩
    change z * b₀ (z⁻¹ * 1) = w
    rw [hb₀_map, mul_inv_cancel_left]
  have htrans_even : ∀ w : FreeGroup X, freeGroupParity X w = 1 → ∃ h ∈ N, h 1 = w := by
    intro w hw
    obtain ⟨k, hk⟩ := (freeGroupParity_eq_one_iff_even_norm w).mp hw
    suffices ∀ m (y : FreeGroup X), FreeGroup.norm y = 2 * m → ∃ h ∈ N, h 1 = y from
      this k w (by omega)
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [FreeGroup.norm_eq_zero.mp (by omega : FreeGroup.norm y = 0)]
      exact ⟨1, N.one_mem, rfl⟩
    | succ m ihm =>
      intro y hy
      have hyne : y ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hy; omega
      have hpy_ne : parent y ≠ 1 := by
        have := norm_parent_add_one hyne
        intro h; rw [h, FreeGroup.norm_one] at this; omega
      let w' := parent (parent y)
      have hw'_norm : FreeGroup.norm w' = 2 * m := by
        have h1 := norm_parent_add_one hyne
        have h2 := norm_parent_add_one hpy_ne
        dsimp only [w']; omega
      obtain ⟨h₁, hh₁N, hh₁1⟩ := ihm w' hw'_norm
      have hdist : wordDist w' y = 2 := by
        have hle : wordDist w' y ≤ 2 := by
          have h1 := wordDist_triangle w' (parent y) y
          have h2 : wordDist w' (parent y) = 1 :=
            wordDist_eq_one_iff_adj.mpr (adj_parent hpy_ne).symm
          have h3 : wordDist (parent y) y = 1 :=
            wordDist_eq_one_iff_adj.mpr (adj_parent hyne).symm
          omega
        have hge : 2 ≤ wordDist w' y := by
          have h1 := wordDist_triangle 1 w' y
          rw [wordDist_one_left, wordDist_one_left] at h1
          omega
        omega
      have hv_norm : FreeGroup.norm (h₁⁻¹ y) = 2 := by
        calc FreeGroup.norm (h₁⁻¹ y) = wordDist 1 (h₁⁻¹ y) := (wordDist_one_left _).symm
          _ = wordDist (h₁ 1) (h₁ (h₁⁻¹ y)) := (wordDist_map h₁.toIso _ _).symm
          _ = wordDist w' y := by rw [hh₁1, h₁.apply_inv_apply]
          _ = 2 := hdist
      obtain ⟨h₂, hh₂N, hh₂1⟩ := htrans2 (h₁⁻¹ y) hv_norm
      refine ⟨h₁ * h₂, N.mul_mem hh₁N hh₂N, ?_⟩
      change h₁ (h₂ 1) = y
      rw [hh₂1, h₁.apply_inv_apply]
  rw [eq_top_iff]
  intro f _
  have hp : freeGroupParity X (f 1) = 1 := by simpa using f.preserves_parity 1
  obtain ⟨h, hhN, hh1⟩ := htrans_even (f 1) hp
  have hstab : h⁻¹ * f ∈ ballStab X 0 := mem_ballStab_zero_iff.mpr (by
    change h⁻¹ (f 1) = 1; rw [← hh1, h.inv_apply_apply])
  have hmul : h * (h⁻¹ * f) ∈ N := N.mul_mem hhN (hball0_le_N hstab)
  simpa using hmul

/-- Two compact open vertex stabilizers (`ballStab X 0` and its `conjLeftTrans (FreeGroup.of x₀)`
conjugate) generate the entire group `AltTreeGroup X`. -/
theorem sup_ballStab_conj_eq_top (hX : 3 ≤ Fintype.card X) (x₀ : X) :
    ballStab X 0 ⊔ (ballStab X 0).map (conjLeftTrans (FreeGroup.of x₀)).toMonoidHom = ⊤ := by
  have h6 := card_prod_bool_ge hX
  let u₀ : FreeGroup X := FreeGroup.of x₀
  let S : Subgroup (AltTreeGroup X) :=
    ballStab X 0 ⊔ (ballStab X 0).map (conjLeftTrans u₀).toMonoidHom
  have hK0 : ballStab X 0 ≤ S := le_sup_left
  have hKu₀ : (ballStab X 0).map (conjLeftTrans u₀).toMonoidHom ≤ S := le_sup_right
  have hu₀_norm : FreeGroup.norm u₀ = 1 := by
    simp [u₀]
  have hu₀_adj : (freeCayleyTree X).Adj 1 u₀ :=
    wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact hu₀_norm)
  -- For any `u ∈ sphere X 1`, `{g | g u = u} ≤ S`.
  have hstab_u : ∀ u : FreeGroup X, FreeGroup.norm u = 1 →
      ∀ g : AltTreeGroup X, g u = u → g ∈ S := by
    intro u hun g hgu
    have hu_adj : (freeCayleyTree X).Adj 1 u :=
      wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; exact hun)
    obtain ⟨σ, hσ⟩ := exists_alt_map_one (by omega)
      (freeCayleyColor X 1 ⟨u₀, hu₀_adj⟩) (freeCayleyColor X 1 ⟨u, hu_adj⟩)
    let r := rootShift σ.1 σ.2
    have hr0 : r ∈ ballStab X 0 := mem_ballStab_zero_iff.mpr (rootShift_one σ.1 σ.2)
    have hru₀ : r u₀ = u :=
      apply_eq_of_freeCayleyColor_eq hu₀_adj hu_adj (rootShift_one σ.1 σ.2)
        (by rw [locPerm_rootShift, hσ])
    let g' := r⁻¹ * g * r
    have hg'u₀ : g' u₀ = u₀ := by
      change r⁻¹ (g (r u₀)) = u₀
      rw [hru₀, hgu, ← hru₀, r.inv_apply_apply]
    have hg'_mem : g' ∈ (ballStab X 0).map (conjLeftTrans u₀).toMonoidHom := by
      refine ⟨conjLeftTrans u₀⁻¹ g', mem_ballStab_zero_iff.mpr ?_, ?_⟩
      · change u₀⁻¹ * g' (u₀⁻¹⁻¹ * 1) = 1
        rw [inv_inv, mul_one, hg'u₀, inv_mul_cancel]
      · ext z; change u₀ * (u₀⁻¹ * g' (u₀⁻¹⁻¹ * (u₀⁻¹ * z))) = g' z; simp
    have hmul : r * g' * r⁻¹ ∈ S :=
      S.mul_mem (S.mul_mem (hK0 hr0) (hKu₀ hg'_mem)) (S.inv_mem (hK0 hr0))
    have heq : r * g' * r⁻¹ = g := by dsimp only [g']; group
    exact heq ▸ hmul
  -- `S` maps `1` to every `w` with `norm w = 2`.
  have htrans2 : ∀ w : FreeGroup X, FreeGroup.norm w = 2 → ∃ h ∈ S, h 1 = w := by
    intro w hwn
    have hwne : w ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hwn; omega
    let u := parent w
    have hun : FreeGroup.norm u = 1 := by have := norm_parent_add_one hwne; dsimp only [u]; omega
    have hune : u ≠ 1 := by intro h; rw [h, FreeGroup.norm_one] at hun; omega
    have hpar_u : parent u = 1 := by
      have := norm_parent_add_one hune; exact FreeGroup.norm_eq_zero.mp (by omega)
    have hadj_u1 : (freeCayleyTree X).Adj u 1 := hpar_u ▸ adj_parent hune
    have hadj_uw : (freeCayleyTree X).Adj u w := (adj_parent hwne).symm
    have hu_odd : freeGroupParity X u ≠ 1 := by
      rw [freeGroupParity_ne_one_iff_odd_norm, hun]; exact odd_one
    obtain ⟨σ, hσ⟩ := exists_alt_map_one (by omega)
      (freeCayleyColor X u ⟨1, hadj_u1⟩) (freeCayleyColor X u ⟨w, hadj_uw⟩)
    let τ : alternatingGroup (X × Bool) :=
      ⟨invLetterPerm X * σ.1 * invLetterPerm X, invLetterPerm_conj_mem_alt σ.2⟩
    let h := conjLeftTrans u (rootShift τ.1 τ.2)
    have hhu : h u = u := by
      change u * rootShift τ.1 τ.2 (u⁻¹ * u) = u
      rw [inv_mul_cancel, rootShift_one, mul_one]
    have hhloc : locPerm h u = σ.1 := by
      rw [locPerm_conjLeftTrans]
      simp only [hu_odd, ↓reduceIte, locPerm_rootShift]
      change invLetterPerm X * (invLetterPerm X * σ.1 * invLetterPerm X) * invLetterPerm X = σ.1
      rw [← mul_assoc, ← mul_assoc, invLetterPerm_mul_self, one_mul, mul_assoc,
        invLetterPerm_mul_self, mul_one]
    have hh1 : h 1 = w :=
      apply_eq_of_freeCayleyColor_eq hadj_u1 hadj_uw hhu (by rw [hhloc, hσ])
    exact ⟨h, hstab_u u hun h hhu, hh1⟩
  have htrans_even : ∀ w : FreeGroup X, freeGroupParity X w = 1 → ∃ h ∈ S, h 1 = w := by
    intro w hw
    obtain ⟨k, hk⟩ := (freeGroupParity_eq_one_iff_even_norm w).mp hw
    suffices ∀ m (y : FreeGroup X), FreeGroup.norm y = 2 * m → ∃ h ∈ S, h 1 = y from
      this k w (by omega)
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [FreeGroup.norm_eq_zero.mp (by omega : FreeGroup.norm y = 0)]
      exact ⟨1, S.one_mem, rfl⟩
    | succ m ihm =>
      intro y hy
      have hyne : y ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hy; omega
      have hpy_ne : parent y ≠ 1 := by
        have := norm_parent_add_one hyne; intro h; rw [h, FreeGroup.norm_one] at this; omega
      let w' := parent (parent y)
      have hw'_norm : FreeGroup.norm w' = 2 * m := by
        have h1 := norm_parent_add_one hyne; have h2 := norm_parent_add_one hpy_ne
        dsimp only [w']; omega
      obtain ⟨h₁, hh₁S, hh₁1⟩ := ihm w' hw'_norm
      have hdist : wordDist w' y = 2 := by
        have hle : wordDist w' y ≤ 2 := by
          have h1 := wordDist_triangle w' (parent y) y
          have h2 : wordDist w' (parent y) = 1 :=
            wordDist_eq_one_iff_adj.mpr (adj_parent hpy_ne).symm
          have h3 : wordDist (parent y) y = 1 :=
            wordDist_eq_one_iff_adj.mpr (adj_parent hyne).symm
          omega
        have hge : 2 ≤ wordDist w' y := by
          have h1 := wordDist_triangle 1 w' y
          rw [wordDist_one_left, wordDist_one_left] at h1; omega
        omega
      have hv_norm : FreeGroup.norm (h₁⁻¹ y) = 2 := by
        calc FreeGroup.norm (h₁⁻¹ y) = wordDist 1 (h₁⁻¹ y) := (wordDist_one_left _).symm
          _ = wordDist (h₁ 1) (h₁ (h₁⁻¹ y)) := (wordDist_map h₁.toIso _ _).symm
          _ = wordDist w' y := by rw [hh₁1, h₁.apply_inv_apply]
          _ = 2 := hdist
      obtain ⟨h₂, hh₂S, hh₂1⟩ := htrans2 (h₁⁻¹ y) hv_norm
      refine ⟨h₁ * h₂, S.mul_mem hh₁S hh₂S, ?_⟩
      change h₁ (h₂ 1) = y
      rw [hh₂1, h₁.apply_inv_apply]
  rw [eq_top_iff]
  intro f _
  have hp : freeGroupParity X (f 1) = 1 := by simpa using f.preserves_parity 1
  obtain ⟨h, hhS, hh1⟩ := htrans_even (f 1) hp
  have hstab : h⁻¹ * f ∈ ballStab X 0 := mem_ballStab_zero_iff.mpr (by
    change h⁻¹ (f 1) = 1; rw [← hh1, h.inv_apply_apply])
  have hmul : h * (h⁻¹ * f) ∈ S := S.mul_mem hhS (hK0 hstab)
  simpa [S, u₀] using hmul

end AltTreeGroup

end TopologicalSimplicity

/-! ### 3. Density Propagation and Discreteness Helpers -/

section DensityHelpers

lemma normal_topologicalClosure_of_dense {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H N : Subgroup G}
    (hdense : H.topologicalClosure = ⊤) (hN : ∀ n ∈ N, ∀ h ∈ H, h * n * h⁻¹ ∈ N) :
    N.topologicalClosure.Normal where
  conj_mem n hn g := by
    have hconj_N : ∀ m ∈ N, g * m * g⁻¹ ∈ N.topologicalClosure := by
      intro m hm
      have hcont : Continuous (fun x : G ↦ x * m * x⁻¹) :=
        ((continuous_id.mul continuous_const).mul continuous_inv)
      have hg_cl : g ∈ closure (H : Set G) := by
        change g ∈ H.topologicalClosure; rw [hdense]; trivial
      exact map_mem_closure (f := fun x : G ↦ x * m * x⁻¹) hcont hg_cl fun h hh ↦ hN m hm h hh
    have hmem : g * n * g⁻¹ ∈ closure (N.topologicalClosure : Set G) :=
      map_mem_closure (f := fun h : G ↦ g * h * g⁻¹)
        (IsTopologicalGroup.continuous_conj g) hn fun m hm ↦ hconj_N m hm
    rwa [N.isClosed_topologicalClosure.closure_eq] at hmem

lemma isClosed_of_inf_open_eq_bot {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {L U : Subgroup G}
    (hU : IsOpen (U : Set G)) (hinf : L ⊓ U = ⊥) :
    IsClosed (L : Set G) := by
  rw [← closure_subset_iff_isClosed]
  intro g hg
  have hgU : IsOpen ((fun x : G ↦ g⁻¹ * x) ⁻¹' (U : Set G)) :=
    hU.preimage (continuous_const.mul continuous_id)
  have hmemU : g ∈ (fun x : G ↦ g⁻¹ * x) ⁻¹' (U : Set G) := by
    change g⁻¹ * g ∈ U; rw [inv_mul_cancel]; exact U.one_mem
  obtain ⟨l, hlU, hlL⟩ := mem_closure_iff.mp hg _ hgU hmemU
  suffices g = l by rwa [this]
  by_contra hne
  obtain ⟨V, W, hV, _, hgV, hlW, hVW⟩ := t2_separation hne
  have hopen : IsOpen (V ∩ (fun x : G ↦ g⁻¹ * x) ⁻¹' (U : Set G)) := hV.inter hgU
  obtain ⟨l', ⟨hl'V, hl'U⟩, hl'L⟩ := mem_closure_iff.mp hg _ hopen ⟨hgV, hmemU⟩
  have hlinv : l⁻¹ * l' ∈ L ⊓ U := by
    refine ⟨L.mul_mem (L.inv_mem hlL) hl'L, ?_⟩
    have h1 : g⁻¹ * l ∈ U := hlU
    have h2 : g⁻¹ * l' ∈ U := hl'U
    have heq : l⁻¹ * l' = (g⁻¹ * l)⁻¹ * (g⁻¹ * l') := by group
    exact heq ▸ U.mul_mem (U.inv_mem h1) h2
  rw [hinf] at hlinv
  have heql : l' = l := (inv_mul_eq_one.mp hlinv).symm
  exact Set.disjoint_left.mp hVW (heql ▸ hl'V) hlW

lemma infinite_altTreeGroup {X : Type*} [Fintype X] [DecidableEq X] (hX : 3 ≤ Fintype.card X) :
    Infinite (AltTreeGroup X) := by
  have hne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := hne
  let f : ℕ → AltTreeGroup X := fun n ↦
    AltTreeGroup.evenTrans (FreeGroup.of x₀ ^ (2 * n)) (by
      rw [map_pow, pow_mul, freeGroupParity_of]
      have hsq : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
      rw [hsq, one_pow])
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  have h1 : FreeGroup.of x₀ ^ (2 * m) = FreeGroup.of x₀ ^ (2 * n) := by
    have := congrArg (fun g : AltTreeGroup X ↦ g 1) hmn
    simpa [f, AltTreeGroup.evenTrans_apply] using this
  let φ : FreeGroup X →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have hφ : φ (FreeGroup.of x₀) = Multiplicative.ofAdd (1 : ℤ) := by simp [φ]
  have h3 := congrArg φ h1
  rw [map_pow, map_pow, hφ, ← ofAdd_nsmul, ← ofAdd_nsmul] at h3
  have h4 := Multiplicative.ofAdd.injective h3
  simp only [nsmul_eq_mul, mul_one] at h4
  omega

lemma dense_of_normal {X Γ : Type*} [Fintype X] [DecidableEq X] [Group Γ]
    (hX : 3 ≤ Fintype.card X) {ρ : Γ →* AltTreeGroup X}
    (hdense : ρ.range.topologicalClosure = ⊤) {N : Subgroup Γ} [N.Normal]
    (hne : N.map ρ ≠ ⊥) :
    (N.map ρ).topologicalClosure = ⊤ := by
  have hnorm : (N.map ρ).topologicalClosure.Normal :=
    normal_topologicalClosure_of_dense hdense fun n hn h hh ↦ by
      rcases hn with ⟨a, haN, rfl⟩
      rcases hh with ⟨g, rfl⟩
      exact ⟨g * a * g⁻¹, ‹N.Normal›.conj_mem a haN g, by simp⟩
  have hsimp := AltTreeGroup.isTopologicallySimple hX (N.map ρ).isClosed_topologicalClosure hnorm
  refine hsimp.resolve_left fun hbot ↦ hne (eq_bot_iff.mpr fun x hx ↦ ?_)
  have hmem : x ∈ (N.map ρ).topologicalClosure := Subgroup.le_topologicalClosure _ hx
  rw [hbot] at hmem
  exact hmem

lemma dense_of_finiteIndex {X Γ : Type*} [Fintype X] [DecidableEq X] [Group Γ]
    (hX : 3 ≤ Fintype.card X) {ρ : Γ →* AltTreeGroup X}
    (hdense : ρ.range.topologicalClosure = ⊤) {Λ : Subgroup Γ} [Λ.FiniteIndex] :
    (Λ.map ρ).topologicalClosure = ⊤ := by
  let Λ₀ : Subgroup Γ := Λ.normalCore
  have _ : Λ₀.FiniteIndex := Subgroup.finiteIndex_normalCore Λ
  have _ : Λ₀.Normal := Λ.normalCore_normal
  have hne : Λ₀.map ρ ≠ ⊥ := by
    intro hbot
    have hfinQ : Finite (Γ ⧸ Λ₀) := Subgroup.finite_quotient_of_finiteIndex
    let qmap : Γ ⧸ Λ₀ → ρ.range :=
      Quotient.lift (fun g : Γ ↦ ⟨ρ g, ⟨g, rfl⟩⟩) fun a b hab ↦ by
        apply Subtype.ext
        have hrel : a⁻¹ * b ∈ Λ₀ := QuotientGroup.leftRel_apply.mp hab
        have h1 : ρ (a⁻¹ * b) ∈ Λ₀.map ρ := ⟨a⁻¹ * b, hrel, rfl⟩
        rw [hbot] at h1
        have h2 : (ρ a)⁻¹ * ρ b = 1 := by simpa [map_mul, map_inv] using h1
        exact inv_mul_eq_one.mp h2
    have hsurj : Function.Surjective qmap := by
      rintro ⟨_, g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    have hfinR : Finite ρ.range := Finite.of_surjective qmap hsurj
    have hclosedR : IsClosed (ρ.range : Set (AltTreeGroup X)) :=
      (Set.toFinite (ρ.range : Set (AltTreeGroup X))).isClosed
    have htopR : (ρ.range : Set (AltTreeGroup X)) = Set.univ := by
      have h1 : closure (ρ.range : Set (AltTreeGroup X)) = Set.univ := by
        rw [← Subgroup.topologicalClosure_coe, hdense, Subgroup.coe_top]
      rwa [hclosedR.closure_eq] at h1
    have hfinA : Finite (AltTreeGroup X) := by
      let e : ρ.range ≃ AltTreeGroup X :=
        { toFun := Subtype.val
          invFun := fun g ↦ ⟨g, by rw [← SetLike.mem_coe, htopR]; trivial⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Finite.of_equiv _ e
    have _ := infinite_altTreeGroup hX
    exact not_finite (AltTreeGroup X)
  have htop₀ : (Λ₀.map ρ).topologicalClosure = ⊤ := dense_of_normal hX hdense hne
  exact eq_top_iff.mpr
    (htop₀ ▸ Subgroup.topologicalClosure_mono (Subgroup.map_mono Λ.normalCore_le))

end DensityHelpers

/-! ### 4. Density and Injectivity of Factor Projections of `burgerMozesAmbient f₀` -/

section AmbientProjections

/-- First factor projection `burgerMozesAmbient f₀ →* AltTreeGroup BMA`. -/
noncomputable def bmProj₁ (f₀ : ℕ) : burgerMozesAmbient f₀ →* AltTreeGroup BMA where
  toFun g :=
    { toIso := BMWGroup.pr₁ (burgerMozesComplex f₀) g.1
      preserves_parity := BMWGroup.evenSubgroup_preserves_parity₁ g.2
      localPerm_mem := burgerMozesAmbient_localPerm₁_mem_alt f₀ g }
  map_one' := by ext u; change BMWGroup.pr₁ (burgerMozesComplex f₀) 1 u = u; simp
  map_mul' g₁ g₂ := by
    ext u
    change BMWGroup.pr₁ (burgerMozesComplex f₀) (g₁.1 * g₂.1) u =
      BMWGroup.pr₁ (burgerMozesComplex f₀) g₁.1 (BMWGroup.pr₁ (burgerMozesComplex f₀) g₂.1 u)
    rw [map_mul]; rfl

/-- Second factor projection `burgerMozesAmbient f₀ →* AltTreeGroup (BMB f₀)`. -/
noncomputable def bmProj₂ (f₀ : ℕ) : burgerMozesAmbient f₀ →* AltTreeGroup (BMB f₀) where
  toFun g :=
    { toIso := BMWGroup.pr₂ (burgerMozesComplex f₀) g.1
      preserves_parity := BMWGroup.evenSubgroup_preserves_parity₂ g.2
      localPerm_mem := burgerMozesAmbient_localPerm₂_mem_alt f₀ g }
  map_one' := by ext v; change BMWGroup.pr₂ (burgerMozesComplex f₀) 1 v = v; simp
  map_mul' g₁ g₂ := by
    ext v
    change BMWGroup.pr₂ (burgerMozesComplex f₀) (g₁.1 * g₂.1) v =
      BMWGroup.pr₂ (burgerMozesComplex f₀) g₁.1 (BMWGroup.pr₂ (burgerMozesComplex f₀) g₂.1 v)
    rw [map_mul]; rfl

@[simp] lemma bmProj₁_apply (f₀ : ℕ) (g : burgerMozesAmbient f₀) (u : FreeGroup BMA) :
    bmProj₁ f₀ g u = BMWGroup.pr₁ (burgerMozesComplex f₀) g.1 u := rfl

@[simp] lemma bmProj₂_apply (f₀ : ℕ) (g : burgerMozesAmbient f₀) (v : FreeGroup (BMB f₀)) :
    bmProj₂ f₀ g v = BMWGroup.pr₂ (burgerMozesComplex f₀) g.1 v := rfl

lemma bmProj₁_conjLeftTrans (f₀ : ℕ) (v : FreeGroup BMA) (g : burgerMozesAmbient f₀) :
    AltTreeGroup.conjLeftTrans v (bmProj₁ f₀ g) ∈ (bmProj₁ f₀).range := by
  let D := burgerMozesComplex f₀
  have hnorm : (burgerMozesAmbient f₀).Normal := (BMWGroup.parityHom D).normal_ker
  let g' : burgerMozesAmbient f₀ :=
    ⟨BMWGroup.inl D v * g.1 * (BMWGroup.inl D v)⁻¹, hnorm.conj_mem g.1 g.2 (BMWGroup.inl D v)⟩
  refine ⟨g', ?_⟩
  ext u
  rw [bmProj₁_apply, AltTreeGroup.conjLeftTrans_apply, bmProj₁_apply]
  change BMWGroup.pr₁ D (BMWGroup.inl D v * g.1 * (BMWGroup.inl D v)⁻¹) u =
    v * BMWGroup.pr₁ D g.1 (v⁻¹ * u)
  rw [map_mul, map_mul, map_inv]
  change BMWGroup.pr₁ D (BMWGroup.inl D v)
    (BMWGroup.pr₁ D g.1 ((BMWGroup.pr₁ D (BMWGroup.inl D v))⁻¹ u)) = _
  rw [BMWGroup.pr₁_inl]
  congr 1; congr 1
  apply (BMWGroup.pr₁ D (BMWGroup.inl D v)).injective
  change (BMWGroup.pr₁ D (BMWGroup.inl D v))
    ((BMWGroup.pr₁ D (BMWGroup.inl D v)).symm u) = _
  rw [(BMWGroup.pr₁ D (BMWGroup.inl D v)).apply_symm_apply, BMWGroup.pr₁_inl, mul_inv_cancel_left]

lemma bmProj₂_conjLeftTrans (f₀ : ℕ) (v : FreeGroup (BMB f₀)) (g : burgerMozesAmbient f₀) :
    AltTreeGroup.conjLeftTrans v (bmProj₂ f₀ g) ∈ (bmProj₂ f₀).range := by
  let D := burgerMozesComplex f₀
  have hnorm : (burgerMozesAmbient f₀).Normal := (BMWGroup.parityHom D).normal_ker
  let g' : burgerMozesAmbient f₀ :=
    ⟨BMWGroup.inr D v * g.1 * (BMWGroup.inr D v)⁻¹, hnorm.conj_mem g.1 g.2 (BMWGroup.inr D v)⟩
  refine ⟨g', ?_⟩
  ext u
  rw [bmProj₂_apply, AltTreeGroup.conjLeftTrans_apply, bmProj₂_apply]
  change BMWGroup.pr₂ D (BMWGroup.inr D v * g.1 * (BMWGroup.inr D v)⁻¹) u =
    v * BMWGroup.pr₂ D g.1 (v⁻¹ * u)
  rw [map_mul, map_mul, map_inv]
  change BMWGroup.pr₂ D (BMWGroup.inr D v)
    (BMWGroup.pr₂ D g.1 ((BMWGroup.pr₂ D (BMWGroup.inr D v))⁻¹ u)) = _
  rw [BMWGroup.pr₂_inr]
  congr 1; congr 1
  apply (BMWGroup.pr₂ D (BMWGroup.inr D v)).injective
  change (BMWGroup.pr₂ D (BMWGroup.inr D v))
    ((BMWGroup.pr₂ D (BMWGroup.inr D v)).symm u) = _
  rw [(BMWGroup.pr₂ D (BMWGroup.inr D v)).apply_symm_apply, BMWGroup.pr₂_inr, mul_inv_cancel_left]

/-- The first factor projection `bmProj₁ f₀` has dense image in `AltTreeGroup BMA`. -/
theorem bmProj₁_dense (f₀ : ℕ) : (bmProj₁ f₀).range.topologicalClosure = ⊤ := by
  let H := (bmProj₁ f₀).range.topologicalClosure
  apply AltTreeGroup.eq_top_of_alt_local_nondiscrete card_BMA_ge
    (bmProj₁ f₀).range.isClosed_topologicalClosure
  · intro v g hg
    exact map_mem_closure (AltTreeGroup.continuous_conjLeftTrans v) hg fun x hx ↦ by
      rcases hx with ⟨a, rfl⟩
      exact bmProj₁_conjLeftTrans f₀ v a
  · intro σ
    obtain ⟨g, h1, hloc⟩ := burgerMozesAmbient_localPerm₁_surj f₀ σ.1 σ.2
    exact ⟨bmProj₁ f₀ g, ⟨Subgroup.le_topologicalClosure _ ⟨g, rfl⟩,
      AltTreeGroup.mem_ballStab_zero_iff.mpr h1⟩, hloc⟩
  · have hinf := burgerMozesAmbient_proj₁_stab_infinite f₀
    let f : {p : ((BMWGroup.pr₁ (burgerMozesComplex f₀)).comp
        (burgerMozesAmbient f₀).subtype).range | p.1 1 = 1} →
        ↥(H ⊓ AltTreeGroup.ballStab BMA 0) := fun x ↦
      ⟨bmProj₁ f₀ x.1.2.choose, Subgroup.le_topologicalClosure _ ⟨x.1.2.choose, rfl⟩,
        AltTreeGroup.mem_ballStab_zero_iff.mpr (by
          have hg := x.1.2.choose_spec
          have h1 : x.1.1 1 = 1 := x.2
          exact (congrArg (fun iso ↦ iso 1) hg).trans h1)⟩
    refine Infinite.of_injective f fun a b hab ↦ ?_
    apply Subtype.ext; apply Subtype.ext
    have hval : bmProj₁ f₀ a.1.2.choose = bmProj₁ f₀ b.1.2.choose := congrArg Subtype.val hab
    have hga := a.1.2.choose_spec
    have hgb := b.1.2.choose_spec
    ext u
    have hu := congrArg (fun k : AltTreeGroup BMA ↦ k u) hval
    change BMWGroup.pr₁ (burgerMozesComplex f₀) a.1.2.choose.1 u =
      BMWGroup.pr₁ (burgerMozesComplex f₀) b.1.2.choose.1 u at hu
    have h1 : a.1.1 u = BMWGroup.pr₁ (burgerMozesComplex f₀) a.1.2.choose.1 u :=
      congrArg (fun iso ↦ iso u) hga.symm
    have h2 : b.1.1 u = BMWGroup.pr₁ (burgerMozesComplex f₀) b.1.2.choose.1 u :=
      congrArg (fun iso ↦ iso u) hgb.symm
    rw [h1, h2, hu]
  · intro u hu
    obtain ⟨g, hg1⟩ := burgerMozesAmbient_proj₁_evenTrans f₀ u hu
    exact ⟨bmProj₁ f₀ g, Subgroup.le_topologicalClosure _ ⟨g, rfl⟩, hg1⟩

/-- The second factor projection `bmProj₂ f₀` has dense image in `AltTreeGroup (BMB f₀)`. -/
theorem bmProj₂_dense (f₀ : ℕ) : (bmProj₂ f₀).range.topologicalClosure = ⊤ := by
  let H := (bmProj₂ f₀).range.topologicalClosure
  apply AltTreeGroup.eq_top_of_alt_local_nondiscrete (by have := card_BMB_ge f₀; omega)
    (bmProj₂ f₀).range.isClosed_topologicalClosure
  · intro v g hg
    exact map_mem_closure (AltTreeGroup.continuous_conjLeftTrans v) hg fun x hx ↦ by
      rcases hx with ⟨a, rfl⟩
      exact bmProj₂_conjLeftTrans f₀ v a
  · intro σ
    obtain ⟨g, h1, hloc⟩ := burgerMozesAmbient_localPerm₂_surj f₀ σ.1 σ.2
    exact ⟨bmProj₂ f₀ g, ⟨Subgroup.le_topologicalClosure _ ⟨g, rfl⟩,
      AltTreeGroup.mem_ballStab_zero_iff.mpr h1⟩, hloc⟩
  · have hinf := burgerMozesAmbient_proj₂_stab_infinite f₀
    let f : {p : ((BMWGroup.pr₂ (burgerMozesComplex f₀)).comp
        (burgerMozesAmbient f₀).subtype).range | p.1 1 = 1} →
        ↥(H ⊓ AltTreeGroup.ballStab (BMB f₀) 0) := fun x ↦
      ⟨bmProj₂ f₀ x.1.2.choose, Subgroup.le_topologicalClosure _ ⟨x.1.2.choose, rfl⟩,
        AltTreeGroup.mem_ballStab_zero_iff.mpr (by
          have hg := x.1.2.choose_spec
          have h1 : x.1.1 1 = 1 := x.2
          exact (congrArg (fun iso ↦ iso 1) hg).trans h1)⟩
    refine Infinite.of_injective f fun a b hab ↦ ?_
    apply Subtype.ext; apply Subtype.ext
    have hval : bmProj₂ f₀ a.1.2.choose = bmProj₂ f₀ b.1.2.choose := congrArg Subtype.val hab
    have hga := a.1.2.choose_spec
    have hgb := b.1.2.choose_spec
    ext v
    have hv := congrArg (fun k : AltTreeGroup (BMB f₀) ↦ k v) hval
    change BMWGroup.pr₂ (burgerMozesComplex f₀) a.1.2.choose.1 v =
      BMWGroup.pr₂ (burgerMozesComplex f₀) b.1.2.choose.1 v at hv
    have h1 : a.1.1 v = BMWGroup.pr₂ (burgerMozesComplex f₀) a.1.2.choose.1 v :=
      congrArg (fun iso ↦ iso v) hga.symm
    have h2 : b.1.1 v = BMWGroup.pr₂ (burgerMozesComplex f₀) b.1.2.choose.1 v :=
      congrArg (fun iso ↦ iso v) hgb.symm
    rw [h1, h2, hv]
  · intro v hv
    obtain ⟨g, hg1⟩ := burgerMozesAmbient_proj₂_evenTrans f₀ v hv
    exact ⟨bmProj₂ f₀ g, Subgroup.le_topologicalClosure _ ⟨g, rfl⟩, hg1⟩

/-- The first factor projection `bmProj₁ f₀` is injective. -/
theorem bmProj₁_ker_eq_bot (f₀ : ℕ) : (bmProj₁ f₀).ker = ⊥ := by
  let K₁ := (bmProj₁ f₀).ker
  let L₂ := K₁.map (bmProj₂ f₀)
  have hfree := (burgerMozesAmbient_isFreeCocompactTreeProductAction f₀).2.2.2.2.2.2.2.2.1
  have hinf_bot : L₂ ⊓ AltTreeGroup.ballStab (BMB f₀) 0 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨g, hgK, rfl⟩, hxb⟩
    have h1 : BMWGroup.pr₁ (burgerMozesComplex f₀) g.1 1 = 1 :=
      congrArg (fun k : AltTreeGroup BMA ↦ k 1) hgK
    have h2 : BMWGroup.pr₂ (burgerMozesComplex f₀) g.1 1 = 1 :=
      AltTreeGroup.mem_ballStab_zero_iff.mp hxb
    have hg1 : g = 1 := hfree g 1 1 h1 h2
    rw [hg1, map_one]; rfl
  have hL₂_closed : IsClosed (L₂ : Set (AltTreeGroup (BMB f₀))) :=
    isClosed_of_inf_open_eq_bot (AltTreeGroup.isOpen_ballStab 0) hinf_bot
  have hL₂_norm : L₂.Normal := by
    have hcl : L₂.topologicalClosure = L₂ :=
      SetLike.coe_injective (by rw [Subgroup.topologicalClosure_coe, hL₂_closed.closure_eq])
    rw [← hcl]
    exact normal_topologicalClosure_of_dense (bmProj₂_dense f₀) fun n hn h hh ↦ by
      rcases hn with ⟨a, haK, rfl⟩
      rcases hh with ⟨g, rfl⟩
      exact ⟨g * a * g⁻¹, (bmProj₁ f₀).normal_ker.conj_mem a haK g, by simp⟩
  have hL₂_bot : L₂ = ⊥ := by
    rcases AltTreeGroup.isTopologicallySimple (by have := card_BMB_ge f₀; omega) hL₂_closed hL₂_norm
      with hbot | htop
    · exact hbot
    · exfalso
      have h6 : 6 ≤ Fintype.card (BMB f₀ × Bool) :=
        AltTreeGroup.card_prod_bool_ge (by have := card_BMB_ge f₀; omega)
      have hne : Nontrivial (alternatingGroup (BMB f₀ × Bool)) :=
        alternatingGroup.nontrivial_of_three_le_card (by rw [Nat.card_eq_fintype_card]; omega)
      obtain ⟨σ, hσ⟩ := exists_ne (1 : alternatingGroup (BMB f₀ × Bool))
      let r := AltTreeGroup.rootShift σ.1 σ.2
      have hr_mem : r ∈ L₂ ⊓ AltTreeGroup.ballStab (BMB f₀) 0 :=
        ⟨htop.symm ▸ Subgroup.mem_top r,
          AltTreeGroup.mem_ballStab_zero_iff.mpr (AltTreeGroup.rootShift_one σ.1 σ.2)⟩
      rw [hinf_bot] at hr_mem
      have hr1 : r = 1 := hr_mem
      have hloc : AltTreeGroup.locPerm r 1 = 1 := by rw [hr1, AltTreeGroup.locPerm_one]
      rw [AltTreeGroup.locPerm_rootShift] at hloc
      exact hσ (Subtype.ext hloc)
  rw [eq_bot_iff]
  intro g hgK
  have hg2 : bmProj₂ f₀ g = 1 := by
    have hmem : bmProj₂ f₀ g ∈ L₂ := ⟨g, hgK, rfl⟩
    rw [hL₂_bot] at hmem
    exact hmem
  exact hfree g 1 1 (congrArg (fun k : AltTreeGroup BMA ↦ k 1) hgK)
    (congrArg (fun k : AltTreeGroup (BMB f₀) ↦ k 1) hg2)

/-- The second factor projection `bmProj₂ f₀` is injective. -/
theorem bmProj₂_ker_eq_bot (f₀ : ℕ) : (bmProj₂ f₀).ker = ⊥ := by
  let K₂ := (bmProj₂ f₀).ker
  let L₁ := K₂.map (bmProj₁ f₀)
  have hfree := (burgerMozesAmbient_isFreeCocompactTreeProductAction f₀).2.2.2.2.2.2.2.2.1
  have hinf_bot : L₁ ⊓ AltTreeGroup.ballStab BMA 0 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨g, hgK, rfl⟩, hxb⟩
    have h1 : BMWGroup.pr₁ (burgerMozesComplex f₀) g.1 1 = 1 :=
      AltTreeGroup.mem_ballStab_zero_iff.mp hxb
    have h2 : BMWGroup.pr₂ (burgerMozesComplex f₀) g.1 1 = 1 :=
      congrArg (fun k : AltTreeGroup (BMB f₀) ↦ k 1) hgK
    have hg1 : g = 1 := hfree g 1 1 h1 h2
    rw [hg1, map_one]; rfl
  have hL₁_closed : IsClosed (L₁ : Set (AltTreeGroup BMA)) :=
    isClosed_of_inf_open_eq_bot (AltTreeGroup.isOpen_ballStab 0) hinf_bot
  have hL₁_norm : L₁.Normal := by
    have hcl : L₁.topologicalClosure = L₁ :=
      SetLike.coe_injective (by rw [Subgroup.topologicalClosure_coe, hL₁_closed.closure_eq])
    rw [← hcl]
    exact normal_topologicalClosure_of_dense (bmProj₁_dense f₀) fun n hn h hh ↦ by
      rcases hn with ⟨a, haK, rfl⟩
      rcases hh with ⟨g, rfl⟩
      exact ⟨g * a * g⁻¹, (bmProj₂ f₀).normal_ker.conj_mem a haK g, by simp⟩
  have hL₁_bot : L₁ = ⊥ := by
    rcases AltTreeGroup.isTopologicallySimple card_BMA_ge hL₁_closed hL₁_norm
      with hbot | htop
    · exact hbot
    · exfalso
      have h6 : 6 ≤ Fintype.card (BMA × Bool) := AltTreeGroup.card_prod_bool_ge card_BMA_ge
      have hne : Nontrivial (alternatingGroup (BMA × Bool)) :=
        alternatingGroup.nontrivial_of_three_le_card (by rw [Nat.card_eq_fintype_card]; omega)
      obtain ⟨σ, hσ⟩ := exists_ne (1 : alternatingGroup (BMA × Bool))
      let r := AltTreeGroup.rootShift σ.1 σ.2
      have hr_mem : r ∈ L₁ ⊓ AltTreeGroup.ballStab BMA 0 :=
        ⟨htop.symm ▸ Subgroup.mem_top r,
          AltTreeGroup.mem_ballStab_zero_iff.mpr (AltTreeGroup.rootShift_one σ.1 σ.2)⟩
      rw [hinf_bot] at hr_mem
      have hr1 : r = 1 := hr_mem
      have hloc : AltTreeGroup.locPerm r 1 = 1 := by rw [hr1, AltTreeGroup.locPerm_one]
      rw [AltTreeGroup.locPerm_rootShift] at hloc
      exact hσ (Subtype.ext hloc)
  rw [eq_bot_iff]
  intro g hgK
  have hg1 : bmProj₁ f₀ g = 1 := by
    have hmem : bmProj₁ f₀ g ∈ L₁ := ⟨g, hgK, rfl⟩
    rw [hL₁_bot] at hmem
    exact hmem
  exact hfree g 1 1 (congrArg (fun k : AltTreeGroup BMA ↦ k 1) hg1)
    (congrArg (fun k : AltTreeGroup (BMB f₀) ↦ k 1) hgK)

theorem bmProj₁_injective (f₀ : ℕ) : Function.Injective (bmProj₁ f₀) :=
  (MonoidHom.ker_eq_bot_iff (bmProj₁ f₀)).mp (bmProj₁_ker_eq_bot f₀)

theorem bmProj₂_injective (f₀ : ℕ) : Function.Injective (bmProj₂ f₀) :=
  (MonoidHom.ker_eq_bot_iff (bmProj₂ f₀)).mp (bmProj₂_ker_eq_bot f₀)

theorem bmProj₁_dense_of_finiteIndex (f₀ : ℕ) (Λ : Subgroup (burgerMozesAmbient f₀))
    [Λ.FiniteIndex] : (Λ.map (bmProj₁ f₀)).topologicalClosure = ⊤ :=
  dense_of_finiteIndex card_BMA_ge (bmProj₁_dense f₀)

theorem bmProj₂_dense_of_finiteIndex (f₀ : ℕ) (Λ : Subgroup (burgerMozesAmbient f₀))
    [Λ.FiniteIndex] : (Λ.map (bmProj₂ f₀)).topologicalClosure = ⊤ :=
  dense_of_finiteIndex (by have := card_BMB_ge f₀; omega) (bmProj₂_dense f₀)

theorem bmProj₁_dense_of_normal_finiteIndex (f₀ : ℕ) (Λ : Subgroup (burgerMozesAmbient f₀))
    [Λ.FiniteIndex] (N : Subgroup Λ) [N.Normal] (hN : N ≠ ⊥) :
    (N.map ((bmProj₁ f₀).comp Λ.subtype)).topologicalClosure = ⊤ := by
  have hdenseΛ : ((bmProj₁ f₀).comp Λ.subtype).range.topologicalClosure = ⊤ := by
    have hr : ((bmProj₁ f₀).comp Λ.subtype).range = Λ.map (bmProj₁ f₀) := by
      ext x; simp [MonoidHom.mem_range, Subgroup.mem_map]
    rw [hr]; exact bmProj₁_dense_of_finiteIndex f₀ Λ
  have hne : N.map ((bmProj₁ f₀).comp Λ.subtype) ≠ ⊥ := by
    intro hbot
    apply hN
    rw [eq_bot_iff]
    intro a haN
    have h1 : bmProj₁ f₀ a.1 ∈ N.map ((bmProj₁ f₀).comp Λ.subtype) := ⟨a, haN, rfl⟩
    rw [hbot] at h1
    exact Subtype.ext (bmProj₁_injective f₀ (by simpa using h1))
  exact dense_of_normal card_BMA_ge hdenseΛ hne

theorem bmProj₂_dense_of_normal_finiteIndex (f₀ : ℕ) (Λ : Subgroup (burgerMozesAmbient f₀))
    [Λ.FiniteIndex] (N : Subgroup Λ) [N.Normal] (hN : N ≠ ⊥) :
    (N.map ((bmProj₂ f₀).comp Λ.subtype)).topologicalClosure = ⊤ := by
  have hdenseΛ : ((bmProj₂ f₀).comp Λ.subtype).range.topologicalClosure = ⊤ := by
    have hr : ((bmProj₂ f₀).comp Λ.subtype).range = Λ.map (bmProj₂ f₀) := by
      ext x; simp [MonoidHom.mem_range, Subgroup.mem_map]
    rw [hr]; exact bmProj₂_dense_of_finiteIndex f₀ Λ
  have hne : N.map ((bmProj₂ f₀).comp Λ.subtype) ≠ ⊥ := by
    intro hbot
    apply hN
    rw [eq_bot_iff]
    intro a haN
    have h1 : bmProj₂ f₀ a.1 ∈ N.map ((bmProj₂ f₀).comp Λ.subtype) := ⟨a, haN, rfl⟩
    rw [hbot] at h1
    exact Subtype.ext (bmProj₂_injective f₀ (by simpa using h1))
  exact dense_of_normal (by have := card_BMB_ge f₀; omega) hdenseΛ hne

end AmbientProjections

end Group.BurgerMozes
