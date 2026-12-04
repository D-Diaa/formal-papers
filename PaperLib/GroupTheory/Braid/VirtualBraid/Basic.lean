module

public import PaperLib.GroupTheory.HomotopyBraid.WeldedBraid

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Virtual Braid Groups, Semidirect Splitting, and the Welded Quotient

This module defines the $n$-strand virtual braid group $VB_n$ (`VirtualBraidGroup n`) by its
standard presentation on classical crossings $\sigma_i$ and virtual crossings $\rho_i$
(`i : Fin (n - 1)`) subject to the classical braid relations, virtual symmetric relations, and
mixed virtual–classical relations, and develops its fundamental structure:

1. **Presentation, universal property, and low-strand triviality**:
   `VirtualBraidGen`, `VirtualBraidGroup.relSet`, `VirtualBraidGroup.relNormal`,
   `VirtualBraidGroup.lift`, `VirtualBraidGroup.hom_ext`, `VirtualBraidGroup.gen_induction_on`,
   all seven defining relation families (plus `mixed_rel_rev` and `mixed_rel_symm`), and
   `subsingleton_zero` / `subsingleton_one`.
2. **Strand permutation, pure virtual braids, exponent sum, and semidirect splitting**:
   the canonical homomorphisms `VirtualBraidGroup.ofBraid : TauCeti.BraidGroup n →*
   VirtualBraidGroup n`, `VirtualBraidGroup.permHom : VirtualBraidGroup n →* Equiv.Perm (Fin n)`,
   `VirtualBraidGroup.sigmaExponentSum : VirtualBraidGroup n →* Multiplicative ℤ`, and Coxeter
   section `VirtualBraidGroup.ofPerm : Equiv.Perm (Fin n) →* VirtualBraidGroup n`, yielding the
   pure virtual braid subgroup `VirtualBraidGroup.pureSubgroup n` ($VP_n$) and the canonical split
   semidirect product isomorphism
   `VirtualBraidGroup.semidirectEquiv : VirtualBraidGroup n ≃* pureSubgroup n ⋊ Equiv.Perm (Fin n)`.
3. **Welded quotient, free-group Artin injectivity, and non-degeneracy witnesses**:
   the surjective welded quotient `VirtualBraidGroup.toWeldedBraidGroup : VirtualBraidGroup n →*
   WeldedBraidGroup n` with kernel `Subgroup.normalClosure (ocRelSet n)` (`ker_toWeldedBraidGroup`)
   and quotient isomorphism `weldedQuotEquiv`, the free-group Artin representation
   `WeldedBraidGroup.freeArtinRep : WeldedBraidGroup n →* MulAut (FreeGroup (Fin n))` proving
   injectivity of `B_n →* WB_n` (`WeldedBraidGroup.ofBraid_injective`) and `B_n →* VB_n`
   (`VirtualBraidGroup.ofBraid_injective`), generator nontriviality and order properties
   (`sigma_ne_one`, `rho_ne_one`, `orderOf_rho`, `sigma_ne_rho`, `sigma_injective`,
   `rho_injective`, `orderOf_sigma_eq_zero`), failure of `(UC)` in `WeldedBraidGroup` for `n ≥ 3`
   (`WeldedBraidGroup.not_uc_rel_of_three_le`), and failure of `(OC)` in `VirtualBraidGroup` for
   `n ≥ 3` (`VirtualBraidGroup.not_oc_rel_of_three_le`) via a twisted virtual Artin action on
   `FreeGroup (Option (Fin n))`.

## Main declarations

- `PaperLib.Group.VirtualBraidGen`, `PaperLib.Group.VirtualBraidGroup.relSet`,
  `PaperLib.Group.VirtualBraidGroup.relNormal`, `PaperLib.Group.VirtualBraidGroup`,
  `PaperLib.Group.VirtualBraidGroup.mk`, `PaperLib.Group.VirtualBraidGroup.sigma`,
  `PaperLib.Group.VirtualBraidGroup.rho`, `PaperLib.Group.VirtualBraidGroup.lift`,
  `PaperLib.Group.VirtualBraidGroup.hom_ext`, `PaperLib.Group.VirtualBraidGroup.gen_induction_on`,
  `PaperLib.Group.VirtualBraidGroup.sigma_mul_sigma_comm`,
  `PaperLib.Group.VirtualBraidGroup.sigma_braid`, `PaperLib.Group.VirtualBraidGroup.rho_mul_self`,
  `PaperLib.Group.VirtualBraidGroup.rho_inv`, `PaperLib.Group.VirtualBraidGroup.rho_mul_rho_comm`,
  `PaperLib.Group.VirtualBraidGroup.rho_braid`,
  `PaperLib.Group.VirtualBraidGroup.sigma_mul_rho_comm`,
  `PaperLib.Group.VirtualBraidGroup.mixed_rel`, `PaperLib.Group.VirtualBraidGroup.mixed_rel_rev`,
  `PaperLib.Group.VirtualBraidGroup.mixed_rel_symm`,
  `PaperLib.Group.VirtualBraidGroup.subsingleton_zero`,
  `PaperLib.Group.VirtualBraidGroup.subsingleton_one`.
- `PaperLib.Group.VirtualBraidGroup.ofBraid`, `PaperLib.Group.VirtualBraidGroup.permHom`,
  `PaperLib.Group.VirtualBraidGroup.ofPerm`, `PaperLib.Group.VirtualBraidGroup.ofPerm_injective`,
  `PaperLib.Group.VirtualBraidGroup.permHom_surjective`,
  `PaperLib.Group.VirtualBraidGroup.pureSubgroup`,
  `PaperLib.Group.VirtualBraidGroup.pureSubgroup_def`,
  `PaperLib.Group.VirtualBraidGroup.sigmaExponentSum`,
  `PaperLib.Group.VirtualBraidGroup.sigmaExponentSum_sigma`,
  `PaperLib.Group.VirtualBraidGroup.sigmaExponentSum_rho`,
  `PaperLib.Group.VirtualBraidGroup.sigmaExponentSum_comp_ofBraid`,
  `PaperLib.Group.VirtualBraidGroup.permConjAct`,
  `PaperLib.Group.VirtualBraidGroup.semidirectEquiv`.
- `PaperLib.Group.VirtualBraidGroup.toWeldedBraidGroup`,
  `PaperLib.Group.VirtualBraidGroup.permHom_toWeldedBraidGroup`,
  `PaperLib.Group.VirtualBraidGroup.toWeldedBraidGroup_surjective`,
  `PaperLib.Group.VirtualBraidGroup.ocRelSet`,
  `PaperLib.Group.VirtualBraidGroup.ker_toWeldedBraidGroup`,
  `PaperLib.Group.VirtualBraidGroup.weldedQuotEquiv`,
  `PaperLib.Group.VirtualBraidGroup.ofBraid_injective`,
  `PaperLib.Group.VirtualBraidGroup.sigma_ne_one`,
  `PaperLib.Group.VirtualBraidGroup.rho_ne_one`,
  `PaperLib.Group.VirtualBraidGroup.orderOf_rho`,
  `PaperLib.Group.VirtualBraidGroup.sigma_ne_rho`,
  `PaperLib.Group.VirtualBraidGroup.sigma_injective`,
  `PaperLib.Group.VirtualBraidGroup.rho_injective`,
  `PaperLib.Group.VirtualBraidGroup.orderOf_sigma_eq_zero`,
  `PaperLib.Group.VirtualBraidGroup.not_oc_rel_of_three_le`,
  `PaperLib.Group.VirtualBraidGroup.not_injective_toWeldedBraidGroup`,
  `PaperLib.Group.VirtualBraidGroup.sigma_ne_rho_three`.
- `PaperLib.WeldedBraidGroup.freeArtinRep`, `PaperLib.WeldedBraidGroup.freeArtinRep_ofBraid`,
  `PaperLib.WeldedBraidGroup.ofBraid_injective`,
  `PaperLib.WeldedBraidGroup.not_uc_rel_of_three_le`.

## References

- L. H. Kauffman, *Virtual Knot Theory*, European J. Combin. 20 (1999), 663–691,
  doi:10.1006/eujc.1999.0314.
- V. V. Vershinin, *On homology of virtual braids and Burau representation*,
  J. Knot Theory Ramifications 10 (2001), 795–812, doi:10.1142/s0218216501001165.
- V. G. Bardakov, *The virtual and universal braids*, Fund. Math. 184 (2004), 1–18,
  doi:10.4064/fm184-0-1.
- S. Kamada, *Braid presentation of virtual knots and welded knots*, Osaka J. Math. 44 (2007),
  425–438, doi:10.18910/12310.
- R. Fenn, R. Rimányi, and C. Rourke, *The braid-permutation group*, Topology 36 (1997),
  123–135, doi:10.1016/0040-9383(95)00072-0.
- C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics, Springer (2008),
  doi:10.1007/978-0-387-68548-9.
-/

public section

namespace PaperLib

open TauCeti.BraidGroup

namespace Group

/-! ### 1. Presentation, Generators, and Universal Property of `VirtualBraidGroup` -/

/-- Generators of the $n$-strand virtual braid group: classical Artin crossings `sigma i` and
virtual (permutation) crossings `rho i` for `i : Fin (n - 1)`. -/
inductive VirtualBraidGen (n : ℕ) : Type
  | /-- Classical braid crossing generator $\sigma_i$. -/
    sigma (i : Fin (n - 1))
  | /-- Virtual (permutation) crossing generator $\rho_i$. -/
    rho (i : Fin (n - 1))
  deriving DecidableEq

namespace VirtualBraidGroup

section Presentation

/-- Defining relator set of the virtual braid group $VB_n$: classical braid relations (BR1)–(BR2),
virtual symmetric relations (SR1)–(SR3), and mixed relations (MR1)–(MR2). -/
def relSet (n : ℕ) : Set (FreeGroup (VirtualBraidGen n)) :=
  let s : Fin (n - 1) → FreeGroup (VirtualBraidGen n) := fun i ↦ FreeGroup.of (.sigma i)
  let r : Fin (n - 1) → FreeGroup (VirtualBraidGen n) := fun i ↦ FreeGroup.of (.rho i)
  { x | (∃ (i j : Fin (n - 1)), i.1 + 1 < j.1 ∧ x = s i * s j * (s j * s i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.1 + 1 = j.1 ∧ x = s i * s j * s i * (s j * s i * s j)⁻¹) ∨
        (∃ (i : Fin (n - 1)), x = r i * r i) ∨
        (∃ (i j : Fin (n - 1)), i.1 + 1 < j.1 ∧ x = r i * r j * (r j * r i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.1 + 1 = j.1 ∧ x = r i * r j * r i * (r j * r i * r j)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), (i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) ∧
          x = s i * r j * (r j * s i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.1 + 1 = j.1 ∧ x = r i * r j * s i * (s j * r i * r j)⁻¹) }

/-- Normal closure of `relSet n` in `FreeGroup (VirtualBraidGen n)`. -/
def relNormal (n : ℕ) : Subgroup (FreeGroup (VirtualBraidGen n)) :=
  Subgroup.normalClosure (relSet n)

/-- Definitional formula for `relNormal n`. -/
lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `relNormal n` in `FreeGroup (VirtualBraidGen n)`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := Subgroup.normalClosure_normal

end Presentation

end VirtualBraidGroup

/-- The $n$-strand virtual braid group $VB_n$, defined as the quotient of
`FreeGroup (VirtualBraidGen n)` by `VirtualBraidGroup.relNormal n`. -/
abbrev VirtualBraidGroup (n : ℕ) : Type :=
  FreeGroup (VirtualBraidGen n) ⧸ VirtualBraidGroup.relNormal n

namespace VirtualBraidGroup

section Basic

/-- Canonical quotient homomorphism `FreeGroup (VirtualBraidGen n) →* VirtualBraidGroup n`. -/
def mk (n : ℕ) : FreeGroup (VirtualBraidGen n) →* VirtualBraidGroup n :=
  QuotientGroup.mk' (relNormal n)

/-- Definitional formula for `mk n`. -/
lemma mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) := (rfl)

/-- The quotient projection `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- An element of `FreeGroup (VirtualBraidGen n)` vanishes in `VirtualBraidGroup n` iff it lies
in `relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {x : FreeGroup (VirtualBraidGen n)} :
    mk n x = 1 ↔ x ∈ relNormal n := QuotientGroup.eq_one_iff x

/-- Quotient induction principle for `VirtualBraidGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : VirtualBraidGroup n → Prop} (w : VirtualBraidGroup n)
    (h : ∀ x : FreeGroup (VirtualBraidGen n), P (mk n x)) : P w := Quotient.inductionOn' w h

/-- The `i`-th classical braid generator $\sigma_i \in VB_n$. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : VirtualBraidGroup n := mk n (FreeGroup.of (.sigma i))

/-- Definitional formula for `sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = mk n (FreeGroup.of (.sigma i)) := (rfl)

/-- The `i`-th virtual (permutation) crossing generator $\rho_i \in VB_n$. -/
def rho {n : ℕ} (i : Fin (n - 1)) : VirtualBraidGroup n := mk n (FreeGroup.of (.rho i))

/-- Definitional formula for `rho i`. -/
lemma rho_def {n : ℕ} (i : Fin (n - 1)) : rho i = mk n (FreeGroup.of (.rho i)) := (rfl)

/-- Generator induction principle for `VirtualBraidGroup n`. -/
theorem gen_induction_on {n : ℕ} {P : VirtualBraidGroup n → Prop} (w : VirtualBraidGroup n)
    (one : P 1) (sigma : ∀ i : Fin (n - 1), P (VirtualBraidGroup.sigma i))
    (rho : ∀ i : Fin (n - 1), P (VirtualBraidGroup.rho i))
    (mul : ∀ a b : VirtualBraidGroup n, P a → P b → P (a * b))
    (inv : ∀ a : VirtualBraidGroup n, P a → P a⁻¹) : P w := by
  induction w with | h x =>
  induction x using FreeGroup.induction_on with
  | one => simpa only [map_one] using one
  | of g => cases g with | sigma i => exact sigma i | rho i => exact rho i
  | inv_of g =>
    rw [map_inv]; cases g with | sigma i => exact inv _ (sigma i) | rho i => exact inv _ (rho i)
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

/-- Universal property of `VirtualBraidGroup n`: families `fs fr : Fin (n - 1) → G` satisfying the
classical braid, virtual symmetric, and mixed relations induce a unique group homomorphism
`VirtualBraidGroup n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (hss_comm : ∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 → fs i * fs j = fs j * fs i)
    (hss_braid : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fs i * fs j * fs i = fs j * fs i * fs j)
    (hrr_self : ∀ i : Fin (n - 1), fr i * fr i = 1)
    (hrr_comm : ∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 → fr i * fr j = fr j * fr i)
    (hrr_braid : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fr i * fr j * fr i = fr j * fr i * fr j)
    (hsr_comm : ∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 → fs i * fr j = fr j * fs i)
    (hmixed : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fr i * fr j * fs i = fs j * fr i * fr j) :
    VirtualBraidGroup n →* G :=
  let φ : FreeGroup (VirtualBraidGen n) →* G :=
    FreeGroup.lift fun g ↦ match g with | .sigma i => fs i | .rho i => fr i
  QuotientGroup.lift (relNormal n) φ fun x hx ↦ by
    have hle : relNormal n ≤ φ.ker := by
      rw [relNormal_def]; refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rcases hy with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ |
        ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ <;>
        simp only [φ, map_mul, map_inv, FreeGroup.lift_apply_of]
      · exact mul_inv_eq_one.mpr (hss_comm hij)
      · exact mul_inv_eq_one.mpr (hss_braid hij)
      · exact hrr_self i
      · exact mul_inv_eq_one.mpr (hrr_comm hij)
      · exact mul_inv_eq_one.mpr (hrr_braid hij)
      · exact mul_inv_eq_one.mpr (hsr_comm hij)
      · exact mul_inv_eq_one.mpr (hmixed hij)
    exact hle hx

/-- Evaluating `lift` on a quotient class `mk n x`. -/
@[simp] theorem lift_mk {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7) (x : FreeGroup (VirtualBraidGen n)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 (mk n x) =
      FreeGroup.lift (fun g ↦ match g with | .sigma i => fs i | .rho i => fr i) x := (rfl)

/-- Evaluating `lift` on a classical generator `sigma i` gives `fs i`. -/
@[simp, grind =] theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7) (i : Fin (n - 1)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 (sigma i) = fs i := by
  rw [sigma_def, lift_mk, FreeGroup.lift_apply_of]

/-- Evaluating `lift` on a virtual generator `rho i` gives `fr i`. -/
@[simp, grind =] theorem lift_rho {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7) (i : Fin (n - 1)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 (rho i) = fr i := by
  rw [rho_def, lift_mk, FreeGroup.lift_apply_of]

/-- Two group homomorphisms out of `VirtualBraidGroup n` agree if they agree on all `sigma i` and
all `rho i`. -/
@[ext] theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : VirtualBraidGroup n →* G}
    (hs : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i))
    (hr : ∀ i : Fin (n - 1), φ (rho i) = ψ (rho i)) : φ = ψ := by
  apply MonoidHom.ext; intro w; induction w using gen_induction_on with
  | one => rw [map_one, map_one] | sigma i => exact hs i | rho i => exact hr i
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb] | inv a ha => rw [map_inv, map_inv, ha]

private lemma eq_of_mul_inv_mem_relSet {n : ℕ} {a b : FreeGroup (VirtualBraidGen n)}
    (h : a * b⁻¹ ∈ relSet n) : mk n a = mk n b := by
  apply eq_of_mul_inv_eq_one; rw [← map_inv, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure h

/-- Distant classical crossings commute in `VirtualBraidGroup n`. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * sigma j = sigma j * sigma i :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inl ⟨i, j, by omega, rfl⟩))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inl ⟨j, i, by omega, rfl⟩)).symm)

/-- Adjacent classical crossings satisfy the braid relation in `VirtualBraidGroup n`. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨j, i, hji, rfl⟩))).symm)

/-- Every virtual generator `rho i` is an involution (`rho i * rho i = 1`). -/
@[simp, grind =] theorem rho_mul_self {n : ℕ} (i : Fin (n - 1)) : rho i * rho i = 1 := by
  rw [rho_def, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))

/-- The inverse of a virtual generator `rho i` is `rho i`. -/
@[simp, grind =] theorem rho_inv {n : ℕ} (i : Fin (n - 1)) : (rho i)⁻¹ = rho i :=
  inv_eq_of_mul_eq_one_right (rho_mul_self i)

/-- Distant virtual crossings commute in `VirtualBraidGroup n`. -/
theorem rho_mul_rho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : rho i * rho j = rho j * rho i :=
  h.elim
    (fun hij ↦ eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩)))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, by omega, rfl⟩))))).symm)

/-- Adjacent virtual crossings satisfy the braid relation in `VirtualBraidGroup n`. -/
theorem rho_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    rho i * rho j * rho i = rho j * rho i * rho j :=
  h.elim
    (fun hij ↦ eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, hji, rfl⟩)))))).symm)

/-- Distant classical and virtual crossings commute in `VirtualBraidGroup n`. -/
theorem sigma_mul_rho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * rho j = rho j * sigma i :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩))))))

/-- Mixed relation $\rho_i \rho_j \sigma_i = \sigma_j \rho_i \rho_j$ for `i.1 + 1 = j.1`. -/
theorem mixed_rel {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho i * rho j * sigma i = sigma j * rho i * rho j :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, h, rfl⟩))))))

/-- Reversed mixed relation $\rho_j \rho_i \sigma_j = \sigma_i \rho_j \rho_i$ for
`i.1 + 1 = j.1`. -/
theorem mixed_rel_rev {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho j * rho i * sigma j = sigma i * rho j * rho i := by
  calc rho j * rho i * sigma j
      = rho j * rho i * (sigma j * rho i * rho j) * rho j * rho i := by
        simp only [mul_assoc, rho_mul_self, mul_one]
    _ = rho j * rho i * (rho i * rho j * sigma i) * rho j * rho i := by rw [mixed_rel h]
    _ = sigma i * rho j * rho i := by
        calc rho j * rho i * (rho i * rho j * sigma i) * rho j * rho i
            = rho j * (rho i * rho i) * rho j * sigma i * rho j * rho i := by group
          _ = (rho j * rho j) * sigma i * rho j * rho i := by rw [rho_mul_self, mul_one]
          _ = sigma i * rho j * rho i := by rw [rho_mul_self, one_mul]

/-- Symmetric mixed relation $\rho_i \rho_j \sigma_i = \sigma_j \rho_i \rho_j$ whenever `i` and `j`
are adjacent (`i.1 + 1 = j.1 ∨ j.1 + 1 = i.1`). -/
theorem mixed_rel_symm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    rho i * rho j * sigma i = sigma j * rho i * rho j :=
  h.elim mixed_rel mixed_rel_rev

private lemma subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1) : Subsingleton (VirtualBraidGroup n) := by
  refine ⟨fun a b ↦ ?_⟩
  have h1 : ∀ w : VirtualBraidGroup n, w = 1 := fun w ↦ by
    induction w using gen_induction_on with
    | one => rfl | sigma i => exact absurd i.2 (by omega) | rho i => exact absurd i.2 (by omega)
    | mul x y hx hy => rw [hx, hy, mul_one] | inv x hx => rw [hx, inv_one]
  rw [h1 a, h1 b]

/-- On zero strands, `VirtualBraidGroup 0` is a subsingleton. -/
theorem subsingleton_zero : Subsingleton (VirtualBraidGroup 0) := subsingleton_of_le_one (by omega)

/-- On one strand, `VirtualBraidGroup 1` is a subsingleton. -/
theorem subsingleton_one : Subsingleton (VirtualBraidGroup 1) := subsingleton_of_le_one (by omega)

end Basic

/-! ### 2. Canonical Homomorphisms, Pure Virtual Subgroup, and Semidirect Splitting -/

section Homomorphisms

/-- Canonical homomorphism `TauCeti.BraidGroup n →* VirtualBraidGroup n` sending
`TauCeti.BraidGroup.sigma i ↦ VirtualBraidGroup.sigma i`. -/
def ofBraid (n : ℕ) : TauCeti.BraidGroup n →* VirtualBraidGroup n :=
  TauCeti.BraidGroup.lift sigma (fun h ↦ sigma_mul_sigma_comm h) (fun h ↦ sigma_braid h)

/-- Evaluating `ofBraid n` on `TauCeti.BraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraid n (TauCeti.BraidGroup.sigma i) = sigma i := by
  rw [ofBraid, TauCeti.BraidGroup.lift_sigma]

/-- Strand-permutation homomorphism `VirtualBraidGroup n →* Equiv.Perm (Fin n)` sending both
`sigma i` and `rho i` to `transposition i`. -/
def permHom (n : ℕ) : VirtualBraidGroup n →* Equiv.Perm (Fin n) :=
  lift transposition transposition
    (fun h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ transposition_braid (Or.inl h)) transposition_mul_self
    (fun h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ transposition_braid (Or.inl h))
    (fun h ↦ transposition_mul_transposition_comm (by omega))
    (fun h ↦ transposition_braid (Or.inl h))

/-- Evaluating `permHom n` on `sigma i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    permHom n (sigma i) = transposition i := by rw [permHom, lift_sigma]

/-- Evaluating `permHom n` on `rho i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_rho {n : ℕ} (i : Fin (n - 1)) :
    permHom n (rho i) = transposition i := by rw [permHom, lift_rho]

/-- `permHom n` restricts along `ofBraid n` to the classical braid permutation homomorphism. -/
@[simp] theorem permHom_ofBraid (n : ℕ) :
    (permHom n).comp (ofBraid n) = TauCeti.BraidGroup.permHom n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, permHom_sigma, TauCeti.BraidGroup.permHom_sigma]

private lemma isLiftable_rho (n : ℕ) : (CoxeterMatrix.A (n - 1)).IsLiftable (rho (n := n)) := by
  intro i j; rcases eq_or_ne i j with rfl | hij; · simp
  have hv : (i : ℕ) ≠ j := fun hv ↦ hij (Fin.ext hv)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [TauCeti.coxeterMatrixA_eq_three hadj]
    calc (rho i * rho j) ^ 3
        = (rho i * rho j * rho i) * (rho j * rho i * rho j) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (rho i * rho j * rho i) * (rho i * rho j * rho i) := by rw [rho_braid hadj]
      _ = 1 := by simp only [mul_assoc, ← mul_assoc (rho i) (rho i), rho_mul_self, one_mul,
          ← mul_assoc (rho j) (rho j)]
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [TauCeti.coxeterMatrixA_eq_two h2, pow_two, mul_assoc, ← mul_assoc (rho j),
      ← rho_mul_rho_comm h2, mul_assoc, rho_mul_self, mul_one, rho_mul_self]

/-- Canonical section `Equiv.Perm (Fin n) →* VirtualBraidGroup n` sending
`transposition i ↦ rho i`. -/
noncomputable def ofPerm (n : ℕ) : Equiv.Perm (Fin n) →* VirtualBraidGroup n :=
  (TauCeti.permCoxeterSystem n).lift ⟨rho, isLiftable_rho n⟩

/-- Evaluating `ofPerm n` on `transposition i` gives `rho i`. -/
@[simp, grind =] theorem ofPerm_transposition {n : ℕ} (i : Fin (n - 1)) :
    ofPerm n (transposition i) = rho i := by
  rw [ofPerm, ← TauCeti.permCoxeterSystem_simple i]
  exact CoxeterSystem.lift_apply_simple (TauCeti.permCoxeterSystem n) (isLiftable_rho n) i

/-- `ofPerm n` is a right inverse to `permHom n` as a group homomorphism. -/
@[simp] theorem permHom_comp_ofPerm (n : ℕ) :
    (permHom n).comp (ofPerm n) = MonoidHom.id (Equiv.Perm (Fin n)) :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, TauCeti.permCoxeterSystem_simple,
      ofPerm_transposition, permHom_rho]

/-- Evaluating `permHom n (ofPerm n π)` returns `π`. -/
@[simp, grind =] theorem permHom_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permHom n (ofPerm n π) = π := DFunLike.congr_fun (permHom_comp_ofPerm n) π

/-- The virtual symmetric embedding `ofPerm n` is injective. -/
theorem ofPerm_injective (n : ℕ) : Function.Injective (ofPerm n) :=
  Function.LeftInverse.injective (permHom_ofPerm (n := n))

/-- The strand-permutation homomorphism `permHom n` is surjective. -/
theorem permHom_surjective (n : ℕ) : Function.Surjective (permHom n) :=
  Function.RightInverse.surjective (permHom_ofPerm (n := n))

/-- The pure virtual braid subgroup $VP_n = \ker(\pi_{VP}) \trianglelefteq VB_n$. -/
def pureSubgroup (n : ℕ) : Subgroup (VirtualBraidGroup n) := (permHom n).ker

/-- Definitional formula for `pureSubgroup n`. -/
lemma pureSubgroup_def (n : ℕ) : pureSubgroup n = (permHom n).ker := (rfl)

/-- `pureSubgroup n` is normal in `VirtualBraidGroup n`. -/
instance instNormalPureSubgroup (n : ℕ) : (pureSubgroup n).Normal :=
  (permHom n).normal_ker

/-- Membership in `pureSubgroup n` is triviality of the induced strand permutation. -/
@[simp, grind =] theorem mem_pureSubgroup_iff {n : ℕ} {w : VirtualBraidGroup n} :
    w ∈ pureSubgroup n ↔ permHom n w = 1 := MonoidHom.mem_ker

/-- Conjugation action of `Equiv.Perm (Fin n)` on `pureSubgroup n` via `ofPerm n`. -/
noncomputable def permConjAct (n : ℕ) :
    Equiv.Perm (Fin n) →* MulAut (pureSubgroup n) where
  toFun π :=
    { toFun := fun p ↦ ⟨ofPerm n π * p.1 * (ofPerm n π)⁻¹,
        (instNormalPureSubgroup n).conj_mem p.1 p.2 (ofPerm n π)⟩
      invFun := fun p ↦ ⟨(ofPerm n π)⁻¹ * p.1 * ofPerm n π, by
        simpa only [inv_inv] using (instNormalPureSubgroup n).conj_mem p.1 p.2 (ofPerm n π)⁻¹⟩
      left_inv := fun p ↦ Subtype.ext (by group)
      right_inv := fun p ↦ Subtype.ext (by group)
      map_mul' := fun p q ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.toMonoidHom_injective <| MonoidHom.ext fun p ↦ Subtype.ext (by simp)
  map_mul' := fun π₁ π₂ ↦ MulEquiv.toMonoidHom_injective <| MonoidHom.ext fun p ↦
    Subtype.ext <| by
      change ofPerm n (π₁ * π₂) * p.1 * (ofPerm n (π₁ * π₂))⁻¹ =
        ofPerm n π₁ * (ofPerm n π₂ * p.1 * (ofPerm n π₂)⁻¹) * (ofPerm n π₁)⁻¹
      simp only [map_mul, mul_inv_rev]; group

/-- Evaluation of `permConjAct n` coerced to `VirtualBraidGroup n`. -/
@[simp, grind =] theorem coe_permConjAct_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : pureSubgroup n) :
    (permConjAct n π p : VirtualBraidGroup n) = ofPerm n π * p.1 * (ofPerm n π)⁻¹ := (rfl)

/-- Canonical semidirect product isomorphism
`VirtualBraidGroup n ≃* pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n)`. -/
noncomputable def semidirectEquiv (n : ℕ) :
    VirtualBraidGroup n ≃* pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n) where
  toFun w := ⟨⟨w * (ofPerm n (permHom n w))⁻¹, by simp⟩, permHom n w⟩
  invFun x := x.left.1 * ofPerm n x.right
  left_inv w := by simp
  right_inv x := by
    ext
    · have hp : permHom n (x.left.1 * ofPerm n x.right) = x.right := by
        simp [mem_pureSubgroup_iff.mp x.left.2]
      simp [hp]
    · simp [mem_pureSubgroup_iff.mp x.left.2]
  map_mul' a b := by
    ext
    · simp only [map_mul, mul_inv_rev, SemidirectProduct.mul_left, Subgroup.coe_mul,
        coe_permConjAct_apply]
      group
    · simp

/-- Forward evaluation of `semidirectEquiv n`. -/
@[simp, grind =] theorem semidirectEquiv_apply {n : ℕ} (w : VirtualBraidGroup n) :
    semidirectEquiv n w = ⟨⟨w * (ofPerm n (permHom n w))⁻¹, by simp⟩, permHom n w⟩ :=
  SemidirectProduct.ext (Subtype.ext (rfl)) (rfl)

/-- Inverse evaluation of `semidirectEquiv n`. -/
@[simp, grind =] theorem semidirectEquiv_symm_apply {n : ℕ}
    (x : pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n)) :
    (semidirectEquiv n).symm x = x.left.1 * ofPerm n x.right := (rfl)

/-- Classical crossing exponent-sum homomorphism `VirtualBraidGroup n →* Multiplicative ℤ`,
sending `sigma i ↦ Multiplicative.ofAdd 1` and `rho i ↦ 1`. -/
def sigmaExponentSum (n : ℕ) : VirtualBraidGroup n →* Multiplicative ℤ :=
  lift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) (fun _ ↦ 1)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ ↦ one_mul 1)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ ↦ by rw [mul_one, one_mul])
    (fun _ ↦ by simp only [one_mul, mul_one])

/-- Evaluating `sigmaExponentSum n` on `sigma i` gives `Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem sigmaExponentSum_sigma {n : ℕ} (i : Fin (n - 1)) :
    sigmaExponentSum n (sigma i) = Multiplicative.ofAdd 1 := by
  rw [sigmaExponentSum, lift_sigma]

/-- Evaluating `sigmaExponentSum n` on `rho i` gives `1`. -/
@[simp, grind =] theorem sigmaExponentSum_rho {n : ℕ} (i : Fin (n - 1)) :
    sigmaExponentSum n (rho i) = 1 := by
  rw [sigmaExponentSum, lift_rho]

/-- `sigmaExponentSum n` restricts along `ofBraid n` to the classical braid exponent sum. -/
@[simp] theorem sigmaExponentSum_comp_ofBraid (n : ℕ) :
    (sigmaExponentSum n).comp (ofBraid n) =
      TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, sigmaExponentSum_sigma,
      TauCeti.BraidGroup.exponentSum_sigma]

end Homomorphisms

/-! ### 3. Welded Quotient and Free-Group Artin Faithfulness for `B_n` -/

section WeldedQuotient

/-- Canonical surjective quotient homomorphism `VirtualBraidGroup n →* WeldedBraidGroup n`
sending `sigma i ↦ WeldedBraidGroup.sigma i` and `rho i ↦ WeldedBraidGroup.rho i`. -/
def toWeldedBraidGroup (n : ℕ) : VirtualBraidGroup n →* WeldedBraidGroup n :=
  lift WeldedBraidGroup.sigma WeldedBraidGroup.rho
    (fun h ↦ WeldedBraidGroup.sigma_mul_sigma_comm (Or.inl (by omega)))
    (fun h ↦ WeldedBraidGroup.sigma_braid (Or.inl h))
    WeldedBraidGroup.rho_mul_self
    (fun h ↦ WeldedBraidGroup.rho_mul_rho_comm (Or.inl (by omega)))
    (fun h ↦ WeldedBraidGroup.rho_braid (Or.inl h))
    (fun h ↦ WeldedBraidGroup.sigma_mul_rho_comm (by
      rcases h with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)))
    (fun h ↦ WeldedBraidGroup.mixed_rel h)

/-- Evaluating `toWeldedBraidGroup n` on `sigma i` gives `WeldedBraidGroup.sigma i`. -/
@[simp, grind =] theorem toWeldedBraidGroup_sigma {n : ℕ} (i : Fin (n - 1)) :
    toWeldedBraidGroup n (sigma i) = WeldedBraidGroup.sigma i := by
  rw [toWeldedBraidGroup, lift_sigma]

/-- Evaluating `toWeldedBraidGroup n` on `rho i` gives `WeldedBraidGroup.rho i`. -/
@[simp, grind =] theorem toWeldedBraidGroup_rho {n : ℕ} (i : Fin (n - 1)) :
    toWeldedBraidGroup n (rho i) = WeldedBraidGroup.rho i := by
  rw [toWeldedBraidGroup, lift_rho]

/-- `toWeldedBraidGroup n` intertwines `ofBraid n` with `WeldedBraidGroup.ofBraid n`. -/
@[simp] theorem toWeldedBraidGroup_ofBraid (n : ℕ) :
    (toWeldedBraidGroup n).comp (ofBraid n) = WeldedBraidGroup.ofBraid n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, toWeldedBraidGroup_sigma,
      WeldedBraidGroup.ofBraid_sigma]

/-- `toWeldedBraidGroup n` intertwines `ofPerm n` with `WeldedBraidGroup.ofPerm n`. -/
@[simp] theorem toWeldedBraidGroup_ofPerm (n : ℕ) :
    (toWeldedBraidGroup n).comp (ofPerm n) = WeldedBraidGroup.ofPerm n :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple, ofPerm_transposition,
      toWeldedBraidGroup_rho, WeldedBraidGroup.ofPerm_transposition]

/-- `permHom n` factors through `toWeldedBraidGroup n` and `WeldedBraidGroup.permHom n`. -/
@[simp] theorem permHom_toWeldedBraidGroup (n : ℕ) :
    (WeldedBraidGroup.permHom n).comp (toWeldedBraidGroup n) = permHom n :=
  hom_ext (fun i ↦ by simp) (fun i ↦ by simp)

/-- `toWeldedBraidGroup n` is surjective. -/
theorem toWeldedBraidGroup_surjective (n : ℕ) :
    Function.Surjective (toWeldedBraidGroup n) := by
  intro w
  induction w using WeldedBraidGroup.gen_induction_on with
  | one => exact ⟨1, map_one _⟩
  | sigma i => exact ⟨sigma i, toWeldedBraidGroup_sigma i⟩
  | rho i => exact ⟨rho i, toWeldedBraidGroup_rho i⟩
  | mul a b ha hb =>
    rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x * y, map_mul _ _ _⟩
  | inv a ha => rcases ha with ⟨x, rfl⟩; exact ⟨x⁻¹, map_inv _ _⟩

/-- The set of over-commute `(OC)` relators in `VirtualBraidGroup n`. -/
def ocRelSet (n : ℕ) : Set (VirtualBraidGroup n) :=
  { x | ∃ (i j : Fin (n - 1)), i.1 + 1 = j.1 ∧
    x = rho i * sigma j * sigma i * (sigma j * sigma i * rho j)⁻¹ }

/-- The kernel of `toWeldedBraidGroup n : VirtualBraidGroup n →* WeldedBraidGroup n` equals the
normal closure of the over-commute relators `ocRelSet n`. -/
theorem ker_toWeldedBraidGroup (n : ℕ) :
    (toWeldedBraidGroup n).ker = Subgroup.normalClosure (ocRelSet n) := by
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · set K := Subgroup.normalClosure (ocRelSet n)
    let q : VirtualBraidGroup n →* VirtualBraidGroup n ⧸ K := QuotientGroup.mk' K
    have hoc : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 →
        q (rho i) * q (sigma j) * q (sigma i) = q (sigma j) * q (sigma i) * q (rho j) := by
      intro i j hij
      apply eq_of_mul_inv_eq_one
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_inv, ← map_mul]
      change QuotientGroup.mk
        (rho i * sigma j * sigma i * (sigma j * sigma i * rho j)⁻¹) = (1 : VirtualBraidGroup n ⧸ K)
      rw [QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure ⟨i, j, hij, rfl⟩
    let φ : WeldedBraidGroup n →* VirtualBraidGroup n ⧸ K :=
      WeldedBraidGroup.lift (fun i ↦ q (sigma i)) (fun i ↦ q (rho i))
        (fun {i j} h ↦ by
          rw [← map_mul, ← map_mul, sigma_mul_sigma_comm (Or.inl (by omega))])
        (fun {i j} h ↦ by
          simp only [← map_mul]; rw [sigma_braid (Or.inl h)])
        (fun i ↦ by simp only [← map_mul, rho_mul_self, map_one])
        (fun {i j} h ↦ by
          rw [← map_mul, ← map_mul, rho_mul_rho_comm (Or.inl (by omega))])
        (fun {i j} h ↦ by
          simp only [← map_mul]; rw [rho_braid (Or.inl h)])
        (fun {i j} h ↦ by
          rw [← map_mul, ← map_mul,
            sigma_mul_rho_comm (h.elim (fun h1 ↦ Or.inl (by omega)) (fun h2 ↦ Or.inr (by omega)))])
        (fun {i j} h ↦ by simp only [← map_mul]; rw [mixed_rel h])
        hoc
    have hcomp : φ.comp (toWeldedBraidGroup n) = q := hom_ext
      (fun i ↦ by
        rw [MonoidHom.comp_apply, toWeldedBraidGroup_sigma]
        dsimp only [φ]; rw [WeldedBraidGroup.lift_sigma])
      (fun i ↦ by
        rw [MonoidHom.comp_apply, toWeldedBraidGroup_rho]
        dsimp only [φ]; rw [WeldedBraidGroup.lift_rho])
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hqx : q x = 1 := by rw [← hcomp, MonoidHom.comp_apply, hx, map_one]
    change QuotientGroup.mk x = (1 : VirtualBraidGroup n ⧸ K) at hqx
    exact (QuotientGroup.eq_one_iff x).mp hqx
  · rintro _ ⟨i, j, hij, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_mul, map_mul,
      toWeldedBraidGroup_rho, toWeldedBraidGroup_sigma, toWeldedBraidGroup_sigma,
      toWeldedBraidGroup_rho, WeldedBraidGroup.oc_rel hij, mul_inv_cancel]

/-- Canonical quotient isomorphism
`VirtualBraidGroup n ⧸ Subgroup.normalClosure (ocRelSet n) ≃* WeldedBraidGroup n`. -/
noncomputable def weldedQuotEquiv (n : ℕ) :
    VirtualBraidGroup n ⧸ Subgroup.normalClosure (ocRelSet n) ≃* WeldedBraidGroup n :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toWeldedBraidGroup n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (toWeldedBraidGroup n)
      (toWeldedBraidGroup_surjective n))

end WeldedQuotient

end VirtualBraidGroup

end Group

/-! ### 4. Free-Group Welded Artin Representation and Injectivity of `B_n → WB_n`, `B_n → VB_n` -/

namespace WeldedBraidGroup

section FreeArtinRep

private def freePermAut {n : ℕ} (i : Fin (n - 1)) : MulAut (FreeGroup (Fin n)) :=
  FreeGroup.freeGroupCongr (transposition i)

private lemma freePermAut_of {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    freePermAut i (FreeGroup.of k) = FreeGroup.of (transposition i k) := by
  rw [freePermAut, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of]

private lemma graffArtinRep_sigma_eq_of_lt {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 < j.1) :
    graffArtinRep n (TauCeti.BraidGroup.sigma i) *
        graffArtinRep n (TauCeti.BraidGroup.sigma j) =
      graffArtinRep n (TauCeti.BraidGroup.sigma j) *
        graffArtinRep n (TauCeti.BraidGroup.sigma i) := by
  rw [← map_mul, ← map_mul, TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inl hij)]

private lemma graffArtinRep_sigma_braid {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    graffArtinRep n (TauCeti.BraidGroup.sigma i) *
        graffArtinRep n (TauCeti.BraidGroup.sigma j) *
        graffArtinRep n (TauCeti.BraidGroup.sigma i) =
      graffArtinRep n (TauCeti.BraidGroup.sigma j) *
        graffArtinRep n (TauCeti.BraidGroup.sigma i) *
        graffArtinRep n (TauCeti.BraidGroup.sigma j) := by
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, TauCeti.BraidGroup.sigma_braid (Or.inl hij)]

private lemma freePermAut_mul_self {n : ℕ} (i : Fin (n - 1)) :
    freePermAut i * freePermAut i = 1 := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change freePermAut i (freePermAut i (FreeGroup.of k)) = FreeGroup.of k
  rw [freePermAut_of, freePermAut_of]
  have hm := congrArg (fun π : Equiv.Perm (Fin n) ↦ π k) (transposition_mul_self i)
  exact congrArg FreeGroup.of hm

private lemma freePermAut_comm {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 < j.1) :
    freePermAut i * freePermAut j = freePermAut j * freePermAut i := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change freePermAut i (freePermAut j (FreeGroup.of k)) =
    freePermAut j (freePermAut i (FreeGroup.of k))
  rw [freePermAut_of, freePermAut_of, freePermAut_of, freePermAut_of]
  have hm := congrArg (fun π : Equiv.Perm (Fin n) ↦ π k)
    (transposition_mul_transposition_comm (Or.inl hij))
  exact congrArg FreeGroup.of hm

private lemma freePermAut_braid {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    freePermAut i * freePermAut j * freePermAut i =
      freePermAut j * freePermAut i * freePermAut j := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change freePermAut i (freePermAut j (freePermAut i (FreeGroup.of k))) =
    freePermAut j (freePermAut i (freePermAut j (FreeGroup.of k)))
  rw [freePermAut_of, freePermAut_of, freePermAut_of, freePermAut_of, freePermAut_of,
    freePermAut_of]
  have hm := congrArg (fun π : Equiv.Perm (Fin n) ↦ π k)
    (transposition_braid (Or.inl hij))
  exact congrArg FreeGroup.of hm

private lemma freePermAut_trans_strand {n : ℕ} (i : Fin (n - 1)) :
    freePermAut i (FreeGroup.of (strand i)) = FreeGroup.of (strandSucc i) := by
  rw [freePermAut_of, transposition_apply_strand]

private lemma freePermAut_trans_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    freePermAut i (FreeGroup.of (strandSucc i)) = FreeGroup.of (strand i) := by
  rw [freePermAut_of, transposition_apply_strandSucc]

private lemma freePermAut_trans_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    freePermAut i (FreeGroup.of k) = FreeGroup.of k := by
  rw [freePermAut_of, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2]

private lemma freeArtin_sigma_perm_comm {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    graffArtinRep n (TauCeti.BraidGroup.sigma i) * freePermAut j =
      freePermAut j * graffArtinRep n (TauCeti.BraidGroup.sigma i) := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change graffArtinRep n (TauCeti.BraidGroup.sigma i) (freePermAut j (FreeGroup.of k)) =
    freePermAut j (graffArtinRep n (TauCeti.BraidGroup.sigma i) (FreeGroup.of k))
  have hsi_sj : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hsi_ssj : strand i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  have hssi_sj : strandSucc i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hssi_ssj : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  by_cases hk1 : k = strand i
  · subst hk1
    rw [freePermAut_trans_of_ne j hsi_sj hsi_ssj, graffArtinRep_sigma_strand,
      freePermAut_trans_of_ne j hssi_sj hssi_ssj]
  · by_cases hk2 : k = strandSucc i
    · subst hk2
      rw [freePermAut_trans_of_ne j hssi_sj hssi_ssj, graffArtinRep_sigma_strandSucc,
        map_mul, map_mul, map_inv, freePermAut_trans_of_ne j hssi_sj hssi_ssj,
        freePermAut_trans_of_ne j hsi_sj hsi_ssj]
    · by_cases hk3 : k = strand j
      · subst hk3
        rw [freePermAut_trans_strand, graffArtinRep_sigma_of_ne i hsi_ssj.symm hssi_ssj.symm,
          graffArtinRep_sigma_of_ne i hsi_sj.symm hssi_sj.symm, freePermAut_trans_strand]
      · by_cases hk4 : k = strandSucc j
        · subst hk4
          rw [freePermAut_trans_strandSucc, graffArtinRep_sigma_of_ne i hsi_sj.symm hssi_sj.symm,
            graffArtinRep_sigma_of_ne i hsi_ssj.symm hssi_ssj.symm, freePermAut_trans_strandSucc]
        · rw [freePermAut_trans_of_ne j hk3 hk4, graffArtinRep_sigma_of_ne i hk1 hk2,
            freePermAut_trans_of_ne j hk3 hk4]

private lemma freeArtin_mixed {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    freePermAut i * freePermAut j * graffArtinRep n (TauCeti.BraidGroup.sigma i) =
      graffArtinRep n (TauCeti.BraidGroup.sigma j) * freePermAut i * freePermAut j := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change freePermAut i (freePermAut j (graffArtinRep n (TauCeti.BraidGroup.sigma i)
      (FreeGroup.of k))) =
    graffArtinRep n (TauCeti.BraidGroup.sigma j) (freePermAut i (freePermAut j (FreeGroup.of k)))
  have hsj : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have h01 : strand i ≠ strandSucc i := strand_ne_strandSucc i
  have h02 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
  have h12 : strand j ≠ strandSucc j := strand_ne_strandSucc j
  have hssi_ssj : strandSucc i ≠ strandSucc j := hsj ▸ h12
  by_cases hk0 : k = strand i
  · subst hk0
    rw [graffArtinRep_sigma_strand, ← hsj, freePermAut_trans_strand,
      freePermAut_trans_of_ne i h02.symm hssi_ssj.symm,
      freePermAut_trans_of_ne j (hsj ▸ h01) h02, freePermAut_trans_strand,
      ← hsj, graffArtinRep_sigma_strand]
  · by_cases hk1 : k = strandSucc i
    · subst hk1
      rw [graffArtinRep_sigma_strandSucc]; simp only [map_mul, map_inv]
      rw [← hsj, freePermAut_trans_strand,
        freePermAut_trans_of_ne i h02.symm hssi_ssj.symm,
        freePermAut_trans_of_ne j (hsj ▸ h01) h02, freePermAut_trans_strand,
        graffArtinRep_sigma_strandSucc, hsj]
    · by_cases hk2 : k = strandSucc j
      · subst hk2
        rw [graffArtinRep_sigma_of_ne i hk0 hk1, freePermAut_trans_strandSucc j, hsj,
          freePermAut_trans_strandSucc i, graffArtinRep_sigma_of_ne j (hsj ▸ h01) h02]
      · rw [graffArtinRep_sigma_of_ne i hk0 hk1,
          freePermAut_trans_of_ne j (hsj ▸ hk1) hk2,
          freePermAut_trans_of_ne i hk0 hk1,
          graffArtinRep_sigma_of_ne j (hsj ▸ hk1) hk2]

private lemma freeArtin_oc {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    freePermAut i * graffArtinRep n (TauCeti.BraidGroup.sigma j) *
        graffArtinRep n (TauCeti.BraidGroup.sigma i) =
      graffArtinRep n (TauCeti.BraidGroup.sigma j) *
        graffArtinRep n (TauCeti.BraidGroup.sigma i) * freePermAut j := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change freePermAut i (graffArtinRep n (TauCeti.BraidGroup.sigma j)
      (graffArtinRep n (TauCeti.BraidGroup.sigma i) (FreeGroup.of k))) =
    graffArtinRep n (TauCeti.BraidGroup.sigma j) (graffArtinRep n (TauCeti.BraidGroup.sigma i)
      (freePermAut j (FreeGroup.of k)))
  have hsj : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have h01 : strand i ≠ strandSucc i := strand_ne_strandSucc i
  have h02 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
  have h12 : strand j ≠ strandSucc j := strand_ne_strandSucc j
  have hssi_ssj : strandSucc i ≠ strandSucc j := hsj ▸ h12
  by_cases hk0 : k = strand i
  · subst hk0
    rw [graffArtinRep_sigma_strand, ← hsj, graffArtinRep_sigma_strand,
      freePermAut_trans_of_ne i h02.symm hssi_ssj.symm,
      freePermAut_trans_of_ne j (hsj ▸ h01) h02, graffArtinRep_sigma_strand, ← hsj,
      graffArtinRep_sigma_strand]
  · by_cases hk1 : k = strandSucc i
    · subst hk1
      rw [graffArtinRep_sigma_strandSucc]; simp only [map_mul, map_inv]
      rw [← hsj, graffArtinRep_sigma_strand,
        graffArtinRep_sigma_of_ne j (hsj ▸ h01) h02,
        freePermAut_trans_of_ne i h02.symm hssi_ssj.symm,
        freePermAut_trans_strand,
        freePermAut_trans_strand, graffArtinRep_sigma_of_ne i h02.symm hssi_ssj.symm,
        graffArtinRep_sigma_strandSucc, hsj]
    · by_cases hk2 : k = strandSucc j
      · subst hk2
        rw [graffArtinRep_sigma_of_ne i hk0 hk1, graffArtinRep_sigma_strandSucc j]
        simp only [map_mul, map_inv]
        rw [freePermAut_trans_of_ne i h02.symm hssi_ssj.symm, hsj,
          freePermAut_trans_strandSucc i, freePermAut_trans_strandSucc j, hsj,
          graffArtinRep_sigma_strandSucc i]
        simp only [map_mul, map_inv]
        rw [← hsj, graffArtinRep_sigma_strand j, graffArtinRep_sigma_of_ne j (hsj ▸ h01) h02]
      · rw [graffArtinRep_sigma_of_ne i hk0 hk1,
          graffArtinRep_sigma_of_ne j (hsj ▸ hk1) hk2,
          freePermAut_trans_of_ne j (hsj ▸ hk1) hk2,
          freePermAut_trans_of_ne i hk0 hk1,
          graffArtinRep_sigma_of_ne i hk0 hk1,
          graffArtinRep_sigma_of_ne j (hsj ▸ hk1) hk2]

/-- The welded Artin representation on the full free group `FreeGroup (Fin n)`, sending
`sigma i ↦ TauCeti.BraidGroup.graffArtinRep n (TauCeti.BraidGroup.sigma i)` and
`rho i ↦ FreeGroup.freeGroupCongr (transposition i)`. -/
def freeArtinRep (n : ℕ) : WeldedBraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  WeldedBraidGroup.lift (fun i ↦ graffArtinRep n (TauCeti.BraidGroup.sigma i)) freePermAut
    graffArtinRep_sigma_eq_of_lt graffArtinRep_sigma_braid
    freePermAut_mul_self freePermAut_comm freePermAut_braid
    freeArtin_sigma_perm_comm freeArtin_mixed freeArtin_oc

/-- Evaluating `freeArtinRep n` on `sigma i` gives
`graffArtinRep n (TauCeti.BraidGroup.sigma i)`. -/
@[simp, grind =] theorem freeArtinRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    freeArtinRep n (WeldedBraidGroup.sigma i) = graffArtinRep n (TauCeti.BraidGroup.sigma i) := by
  rw [freeArtinRep, WeldedBraidGroup.lift_sigma]

/-- Evaluating `freeArtinRep n` on `rho i` gives `FreeGroup.freeGroupCongr (transposition i)`. -/
@[simp, grind =] theorem freeArtinRep_rho {n : ℕ} (i : Fin (n - 1)) :
    freeArtinRep n (WeldedBraidGroup.rho i) = FreeGroup.freeGroupCongr (transposition i) := by
  rw [freeArtinRep, WeldedBraidGroup.lift_rho]; rfl

/-- `freeArtinRep n` restricts along `WeldedBraidGroup.ofBraid n` to
`TauCeti.BraidGroup.graffArtinRep n`. -/
@[simp] theorem freeArtinRep_ofBraid (n : ℕ) :
    (freeArtinRep n).comp (WeldedBraidGroup.ofBraid n) = graffArtinRep n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, WeldedBraidGroup.ofBraid_sigma, freeArtinRep_sigma]

/-- The canonical classical-to-welded homomorphism `WeldedBraidGroup.ofBraid n :
TauCeti.BraidGroup n →* WeldedBraidGroup n` is injective for every `n`. -/
theorem ofBraid_injective (n : ℕ) : Function.Injective (WeldedBraidGroup.ofBraid n) := by
  have hcomp : Function.Injective ((freeArtinRep n).comp (WeldedBraidGroup.ofBraid n)) := by
    rw [freeArtinRep_ofBraid]; exact graffArtinRep_injective n
  exact Function.Injective.of_comp hcomp

private def truncFinFour (n : ℕ) : Fin n → FreeGroup (Fin 4) := fun k ↦
  if k.1 = 0 then FreeGroup.of 0
  else if k.1 = 1 then FreeGroup.of 1
  else if k.1 = 2 then FreeGroup.of 2
  else FreeGroup.of 3

/-- For every `n ≥ 3`, the under-commute relation `(UC)` fails in `WeldedBraidGroup n`:
$\rho_1 \sigma_0 \sigma_1 \ne \sigma_0 \sigma_1 \rho_0$. -/
theorem not_uc_rel_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    WeldedBraidGroup.rho (n := n) ⟨1, by omega⟩ * WeldedBraidGroup.sigma ⟨0, by omega⟩ *
        WeldedBraidGroup.sigma ⟨1, by omega⟩ ≠
      WeldedBraidGroup.sigma ⟨0, by omega⟩ * WeldedBraidGroup.sigma ⟨1, by omega⟩ *
        WeldedBraidGroup.rho ⟨0, by omega⟩ := by
  intro h
  set i₀ : Fin (n - 1) := ⟨0, by omega⟩
  set i₁ : Fin (n - 1) := ⟨1, by omega⟩
  have hk0 : (⟨0, by omega⟩ : Fin n) = strand i₀ := Fin.ext (by simp [i₀])
  have hk1 : (⟨1, by omega⟩ : Fin n) = strandSucc i₀ := Fin.ext (by simp [i₀])
  have hk1' : (⟨1, by omega⟩ : Fin n) = strand i₁ := Fin.ext (by simp [i₁])
  have hk2 : (⟨2, by omega⟩ : Fin n) = strandSucc i₁ := Fin.ext (by simp [i₁])
  let φ : FreeGroup (Fin n) →* FreeGroup (Fin 4) := FreeGroup.lift (truncFinFour n)
  have hev := congrArg
    (fun w : WeldedBraidGroup n ↦ φ (freeArtinRep n w (FreeGroup.of (strandSucc i₁)))) h
  have hs1_2 := graffArtinRep_sigma_strandSucc i₁
  have hs0_2 := graffArtinRep_sigma_of_ne i₀ (k := strandSucc i₁)
    (Fin.ne_of_val_ne (by simp [i₀, i₁])) (Fin.ne_of_val_ne (by simp [i₀, i₁]))
  have hs0_1 : graffArtinRep n (TauCeti.BraidGroup.sigma i₀) (FreeGroup.of (strand i₁)) =
      (FreeGroup.of (strand i₁))⁻¹ * FreeGroup.of (strand i₀) * FreeGroup.of (strand i₁) := by
    rw [← hk1', hk1]; exact graffArtinRep_sigma_strandSucc i₀
  have hr1_1 := freePermAut_trans_strand i₁
  have hr1_2 := freePermAut_trans_strandSucc i₁
  have hr1_0 := freePermAut_trans_of_ne i₁ (k := strand i₀)
    (Fin.ne_of_val_ne (by simp [i₀, i₁])) (Fin.ne_of_val_ne (by simp [i₀, i₁]))
  have hr0_2 := freePermAut_trans_of_ne i₀ (k := strandSucc i₁)
    (Fin.ne_of_val_ne (by simp [i₀, i₁])) (Fin.ne_of_val_ne (by simp [i₀, i₁]))
  simp only [map_mul, MulAut.mul_apply, freeArtinRep_rho, freeArtinRep_sigma] at hev
  change φ (freePermAut i₁ (graffArtinRep n (TauCeti.BraidGroup.sigma i₀)
      (graffArtinRep n (TauCeti.BraidGroup.sigma i₁) (FreeGroup.of (strandSucc i₁))))) =
    φ (graffArtinRep n (TauCeti.BraidGroup.sigma i₀)
      (graffArtinRep n (TauCeti.BraidGroup.sigma i₁)
        (freePermAut i₀ (FreeGroup.of (strandSucc i₁))))) at hev
  rw [hs1_2] at hev; simp only [map_mul, map_inv] at hev
  rw [hs0_2, hs0_1] at hev; simp only [map_mul, map_inv] at hev
  rw [hr1_2, hr1_1, hr1_0, hr0_2, hs1_2] at hev; simp only [map_mul, map_inv] at hev
  rw [hs0_2, hs0_1, ← hk0, ← hk1', ← hk2] at hev
  simp only [map_mul, map_inv, φ, FreeGroup.lift_apply_of, truncFinFour] at hev
  have hne : ((FreeGroup.of (1 : Fin 4))⁻¹ * (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 *
      FreeGroup.of 2 * FreeGroup.of 1).toWord ≠
      ((FreeGroup.of (2 : Fin 4))⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 *
      FreeGroup.of 1 * FreeGroup.of 2).toWord := by decide
  apply hne; exact congrArg FreeGroup.toWord (by simpa [mul_assoc] using hev)

end FreeArtinRep

end WeldedBraidGroup

namespace Group

namespace VirtualBraidGroup

section InjectivityAndNonVacuity

/-- The canonical classical-to-virtual homomorphism `VirtualBraidGroup.ofBraid n :
TauCeti.BraidGroup n →* VirtualBraidGroup n` is injective for every `n`. -/
theorem ofBraid_injective (n : ℕ) : Function.Injective (ofBraid n) := by
  have hcomp : Function.Injective ((toWeldedBraidGroup n).comp (ofBraid n)) := by
    rw [toWeldedBraidGroup_ofBraid]; exact WeldedBraidGroup.ofBraid_injective n
  exact Function.Injective.of_comp hcomp

private def twistSigmaFun {n : ℕ} (i : Fin (n - 1)) :
    Option (Fin n) → FreeGroup (Option (Fin n))
  | none => FreeGroup.of none
  | some k =>
    if k = strand i then FreeGroup.of (some (strandSucc i))
    else if k = strandSucc i then
      (FreeGroup.of (some (strandSucc i)))⁻¹ * FreeGroup.of (some (strand i)) *
        FreeGroup.of (some (strandSucc i))
    else FreeGroup.of (some k)

private def twistSigmaInvFun {n : ℕ} (i : Fin (n - 1)) :
    Option (Fin n) → FreeGroup (Option (Fin n))
  | none => FreeGroup.of none
  | some k =>
    if k = strand i then
      FreeGroup.of (some (strand i)) * FreeGroup.of (some (strandSucc i)) *
        (FreeGroup.of (some (strand i)))⁻¹
    else if k = strandSucc i then FreeGroup.of (some (strand i))
    else FreeGroup.of (some k)

private def twistSigmaAut {n : ℕ} (i : Fin (n - 1)) : MulAut (FreeGroup (Option (Fin n))) :=
  let fwd := FreeGroup.lift (twistSigmaFun i)
  let bwd := FreeGroup.lift (twistSigmaInvFun i)
  { toFun := fwd
    invFun := bwd
    left_inv := fun w ↦ by
      have hcomp : bwd.comp fwd = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun o ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, FreeGroup.lift_apply_of]
        rcases o with _ | k
        · rfl
        · dsimp only [twistSigmaFun]
          split_ifs with h1 h2
          · subst h1; simp [twistSigmaInvFun, (strand_ne_strandSucc i).symm]
          · subst h2; simp [twistSigmaInvFun, h1]; group
          · simp [twistSigmaInvFun, h1, h2]
      exact DFunLike.congr_fun hcomp w
    right_inv := fun w ↦ by
      have hcomp : fwd.comp bwd = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun o ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, FreeGroup.lift_apply_of]
        rcases o with _ | k
        · rfl
        · dsimp only [twistSigmaInvFun]
          split_ifs with h1 h2
          · subst h1; simp [twistSigmaFun, (strand_ne_strandSucc i).symm]; group
          · subst h2; simp [twistSigmaFun]
          · simp [twistSigmaFun, h1, h2]
      exact DFunLike.congr_fun hcomp w
    map_mul' := map_mul fwd }

private def twistRhoFun {n : ℕ} (i : Fin (n - 1)) :
    Option (Fin n) → FreeGroup (Option (Fin n))
  | none => FreeGroup.of none
  | some k =>
    if k = strand i then
      FreeGroup.of none * FreeGroup.of (some (strandSucc i)) * (FreeGroup.of none)⁻¹
    else if k = strandSucc i then
      (FreeGroup.of none)⁻¹ * FreeGroup.of (some (strand i)) * FreeGroup.of none
    else FreeGroup.of (some k)

private def twistRhoAut {n : ℕ} (i : Fin (n - 1)) : MulAut (FreeGroup (Option (Fin n))) :=
  let fwd := FreeGroup.lift (twistRhoFun i)
  have hinv : fwd.comp fwd = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun o ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, FreeGroup.lift_apply_of]
    rcases o with _ | k
    · rfl
    · dsimp only [twistRhoFun]
      split_ifs with h1 h2
      · subst h1; simp [twistRhoFun, (strand_ne_strandSucc i).symm]; group
      · subst h2; simp [twistRhoFun]; group
      · simp [twistRhoFun, h1, h2]
  { toFun := fwd, invFun := fwd
    left_inv := DFunLike.congr_fun hinv, right_inv := DFunLike.congr_fun hinv
    map_mul' := map_mul fwd }

private lemma twistSigmaAut_none {n : ℕ} (i : Fin (n - 1)) :
    twistSigmaAut i (FreeGroup.of none) = FreeGroup.of none := by
  change FreeGroup.lift (twistSigmaFun i) (FreeGroup.of none) = _; simp [twistSigmaFun]

private lemma twistSigmaAut_strand {n : ℕ} (i : Fin (n - 1)) :
    twistSigmaAut i (FreeGroup.of (some (strand i))) = FreeGroup.of (some (strandSucc i)) := by
  change FreeGroup.lift (twistSigmaFun i) (FreeGroup.of (some (strand i))) = _
  simp [twistSigmaFun]

private lemma twistSigmaAut_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    twistSigmaAut i (FreeGroup.of (some (strandSucc i))) =
      (FreeGroup.of (some (strandSucc i)))⁻¹ * FreeGroup.of (some (strand i)) *
        FreeGroup.of (some (strandSucc i)) := by
  change FreeGroup.lift (twistSigmaFun i) (FreeGroup.of (some (strandSucc i))) = _
  simp [twistSigmaFun, (strand_ne_strandSucc i).symm]

private lemma twistSigmaAut_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    twistSigmaAut i (FreeGroup.of (some k)) = FreeGroup.of (some k) := by
  change FreeGroup.lift (twistSigmaFun i) (FreeGroup.of (some k)) = _
  simp [twistSigmaFun, hk1, hk2]

private lemma twistRhoAut_none {n : ℕ} (i : Fin (n - 1)) :
    twistRhoAut i (FreeGroup.of none) = FreeGroup.of none := by
  change FreeGroup.lift (twistRhoFun i) (FreeGroup.of none) = _; simp [twistRhoFun]

private lemma twistRhoAut_strand {n : ℕ} (i : Fin (n - 1)) :
    twistRhoAut i (FreeGroup.of (some (strand i))) =
      FreeGroup.of none * FreeGroup.of (some (strandSucc i)) * (FreeGroup.of none)⁻¹ := by
  change FreeGroup.lift (twistRhoFun i) (FreeGroup.of (some (strand i))) = _
  simp [twistRhoFun]

private lemma twistRhoAut_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    twistRhoAut i (FreeGroup.of (some (strandSucc i))) =
      (FreeGroup.of none)⁻¹ * FreeGroup.of (some (strand i)) * FreeGroup.of none := by
  change FreeGroup.lift (twistRhoFun i) (FreeGroup.of (some (strandSucc i))) = _
  simp [twistRhoFun, (strand_ne_strandSucc i).symm]

private lemma twistRhoAut_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    twistRhoAut i (FreeGroup.of (some k)) = FreeGroup.of (some k) := by
  change FreeGroup.lift (twistRhoFun i) (FreeGroup.of (some k)) = _
  simp [twistRhoFun, hk1, hk2]

private def twistVirtualRep (n : ℕ) :
    VirtualBraidGroup n →* MulAut (FreeGroup (Option (Fin n))) :=
  lift twistSigmaAut twistRhoAut
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro o
      rcases o with _ | k
      · simp [twistSigmaAut_none]
      · change twistSigmaAut i (twistSigmaAut j (FreeGroup.of (some k))) =
          twistSigmaAut j (twistSigmaAut i (FreeGroup.of (some k)))
        have h02 : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
        have h03 : strand i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
        have h12 : strandSucc i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
        have h13 : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
        by_cases hk0 : k = strand i
        · subst hk0; rw [twistSigmaAut_of_ne j h02 h03, twistSigmaAut_strand,
            twistSigmaAut_of_ne j h12 h13]
        · by_cases hk1 : k = strandSucc i
          · subst hk1; rw [twistSigmaAut_of_ne j h12 h13, twistSigmaAut_strandSucc]
            simp only [map_mul, map_inv]
            rw [twistSigmaAut_of_ne j h12 h13, twistSigmaAut_of_ne j h02 h03]
          · by_cases hk2 : k = strand j
            · subst hk2; rw [twistSigmaAut_strand, twistSigmaAut_of_ne i h03.symm h13.symm,
                twistSigmaAut_of_ne i h02.symm h12.symm, twistSigmaAut_strand]
            · by_cases hk3 : k = strandSucc j
              · subst hk3
                rw [twistSigmaAut_strandSucc j]; simp only [map_mul, map_inv]
                rw [twistSigmaAut_of_ne i h03.symm h13.symm,
                  twistSigmaAut_of_ne i h02.symm h12.symm, twistSigmaAut_strandSucc j]
              · rw [twistSigmaAut_of_ne j hk2 hk3, twistSigmaAut_of_ne i hk0 hk1,
                  twistSigmaAut_of_ne j hk2 hk3])
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro o
      rcases o with _ | k
      · simp [twistSigmaAut_none]
      · change twistSigmaAut i (twistSigmaAut j (twistSigmaAut i (FreeGroup.of (some k)))) =
          twistSigmaAut j (twistSigmaAut i (twistSigmaAut j (FreeGroup.of (some k))))
        have hsj : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
        have h01 := strand_ne_strandSucc i
        have h02 := strand_ne_strandSucc_of_succ hij
        have h12 := strand_ne_strandSucc j
        have hssi_ssj : strandSucc i ≠ strandSucc j := hsj ▸ h12
        by_cases hk0 : k = strand i
        · subst hk0; rw [twistSigmaAut_strand, ← hsj, twistSigmaAut_strand,
            twistSigmaAut_of_ne i h02.symm hssi_ssj.symm, twistSigmaAut_of_ne j (hsj ▸ h01) h02,
            twistSigmaAut_strand, ← hsj, twistSigmaAut_strand]
        · by_cases hk1 : k = strandSucc i
          · subst hk1
            have hsj_s : twistSigmaAut j (FreeGroup.of (some (strandSucc i))) =
                FreeGroup.of (some (strandSucc j)) := by
              rw [← hsj]; exact twistSigmaAut_strand j
            rw [twistSigmaAut_strandSucc i]; simp only [map_mul, map_inv]
            rw [hsj_s, twistSigmaAut_of_ne j (hsj ▸ h01) h02]
            rw [twistSigmaAut_of_ne i h02.symm hssi_ssj.symm, twistSigmaAut_strand i,
              twistSigmaAut_strandSucc j, ← hsj]
          · by_cases hk2 : k = strandSucc j
            · subst hk2
              have hsi_ss : twistSigmaAut i (FreeGroup.of (some (strand j))) =
                  (FreeGroup.of (some (strandSucc i)))⁻¹ * FreeGroup.of (some (strand i)) *
                    FreeGroup.of (some (strandSucc i)) := by
                rw [hsj]; exact twistSigmaAut_strandSucc i
              have hsj_s : twistSigmaAut j (FreeGroup.of (some (strandSucc i))) =
                  FreeGroup.of (some (strandSucc j)) := by
                rw [← hsj]; exact twistSigmaAut_strand j
              rw [twistSigmaAut_of_ne i hk0 hk1, twistSigmaAut_strandSucc j]
              simp only [map_mul, map_inv]
              rw [twistSigmaAut_of_ne i hk0 hk1, hsi_ss]
              simp only [map_mul, map_inv]
              rw [twistSigmaAut_strandSucc j, hsj_s, twistSigmaAut_of_ne j (hsj ▸ h01) h02, ← hsj]
              group
            · rw [twistSigmaAut_of_ne i hk0 hk1, twistSigmaAut_of_ne j (hsj ▸ hk1) hk2,
                twistSigmaAut_of_ne i hk0 hk1, twistSigmaAut_of_ne j (hsj ▸ hk1) hk2])
    (fun i ↦ by
      apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro o
      exact (twistRhoAut i).left_inv (FreeGroup.of o))
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro o
      rcases o with _ | k
      · simp [twistRhoAut_none]
      · change twistRhoAut i (twistRhoAut j (FreeGroup.of (some k))) =
          twistRhoAut j (twistRhoAut i (FreeGroup.of (some k)))
        have h02 : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
        have h03 : strand i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
        have h12 : strandSucc i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
        have h13 : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
        by_cases hk0 : k = strand i
        · subst hk0; rw [twistRhoAut_of_ne j h02 h03, twistRhoAut_strand]
          simp only [map_mul, map_inv, twistRhoAut_none]
          rw [twistRhoAut_of_ne j h12 h13]
        · by_cases hk1 : k = strandSucc i
          · subst hk1; rw [twistRhoAut_of_ne j h12 h13, twistRhoAut_strandSucc]
            simp only [map_mul, map_inv, twistRhoAut_none]
            rw [twistRhoAut_of_ne j h02 h03]
          · by_cases hk2 : k = strand j
            · subst hk2; rw [twistRhoAut_strand]
              simp only [map_mul, map_inv, twistRhoAut_none]
              rw [twistRhoAut_of_ne i h03.symm h13.symm,
                twistRhoAut_of_ne i h02.symm h12.symm, twistRhoAut_strand]
            · by_cases hk3 : k = strandSucc j
              · subst hk3; rw [twistRhoAut_strandSucc j]
                simp only [map_mul, map_inv, twistRhoAut_none]
                rw [twistRhoAut_of_ne i h03.symm h13.symm,
                  twistRhoAut_of_ne i h02.symm h12.symm, twistRhoAut_strandSucc j]
              · rw [twistRhoAut_of_ne j hk2 hk3, twistRhoAut_of_ne i hk0 hk1,
                  twistRhoAut_of_ne j hk2 hk3])
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro o
      rcases o with _ | k
      · simp [twistRhoAut_none]
      · change twistRhoAut i (twistRhoAut j (twistRhoAut i (FreeGroup.of (some k)))) =
          twistRhoAut j (twistRhoAut i (twistRhoAut j (FreeGroup.of (some k))))
        have hsj : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
        have h01 := strand_ne_strandSucc i
        have h02 := strand_ne_strandSucc_of_succ hij
        have h12 := strand_ne_strandSucc j
        have hssi_ssj : strandSucc i ≠ strandSucc j := hsj ▸ h12
        by_cases hk0 : k = strand i
        · subst hk0
          have hrj_s : twistRhoAut j (FreeGroup.of (some (strandSucc i))) =
              FreeGroup.of none * FreeGroup.of (some (strandSucc j)) * (FreeGroup.of none)⁻¹ := by
            rw [← hsj]; exact twistRhoAut_strand j
          rw [twistRhoAut_strand i]; simp only [map_mul, map_inv, twistRhoAut_none]
          rw [hrj_s]; simp only [map_mul, map_inv, twistRhoAut_none]
          rw [twistRhoAut_of_ne i h02.symm hssi_ssj.symm, twistRhoAut_of_ne j (hsj ▸ h01) h02,
            twistRhoAut_strand i]; simp only [map_mul, map_inv, twistRhoAut_none]
          rw [hrj_s]
        · by_cases hk1 : k = strandSucc i
          · subst hk1
            have hrj_s : twistRhoAut j (FreeGroup.of (some (strandSucc i))) =
                FreeGroup.of none * FreeGroup.of (some (strandSucc j)) *
                  (FreeGroup.of none)⁻¹ := by
              rw [← hsj]; exact twistRhoAut_strand j
            rw [twistRhoAut_strandSucc i]; simp only [map_mul, map_inv, twistRhoAut_none]
            rw [twistRhoAut_of_ne j (hsj ▸ h01) h02]
            rw [twistRhoAut_strand i, hrj_s]; simp only [map_mul, map_inv, twistRhoAut_none]
            rw [twistRhoAut_of_ne i h02.symm hssi_ssj.symm]
            rw [twistRhoAut_strandSucc j, hsj]; group
          · by_cases hk2 : k = strandSucc j
            · subst hk2
              have hri_ss : twistRhoAut i (FreeGroup.of (some (strand j))) =
                  (FreeGroup.of none)⁻¹ * FreeGroup.of (some (strand i)) * FreeGroup.of none := by
                rw [hsj]; exact twistRhoAut_strandSucc i
              rw [twistRhoAut_of_ne i hk0 hk1, twistRhoAut_strandSucc j]
              simp only [map_mul, map_inv, twistRhoAut_none, hri_ss]
              rw [twistRhoAut_of_ne j (hsj ▸ h01) h02]
            · rw [twistRhoAut_of_ne i hk0 hk1, twistRhoAut_of_ne j (hsj ▸ hk1) hk2,
                twistRhoAut_of_ne i hk0 hk1, twistRhoAut_of_ne j (hsj ▸ hk1) hk2])
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro o
      rcases o with _ | k
      · simp [twistSigmaAut_none, twistRhoAut_none]
      · change twistSigmaAut i (twistRhoAut j (FreeGroup.of (some k))) =
          twistRhoAut j (twistSigmaAut i (FreeGroup.of (some k)))
        have h02 : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
        have h03 : strand i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
        have h12 : strandSucc i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
        have h13 : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
        by_cases hk0 : k = strand i
        · subst hk0; rw [twistRhoAut_of_ne j h02 h03, twistSigmaAut_strand,
            twistRhoAut_of_ne j h12 h13]
        · by_cases hk1 : k = strandSucc i
          · subst hk1; rw [twistRhoAut_of_ne j h12 h13, twistSigmaAut_strandSucc]
            simp only [map_mul, map_inv]
            rw [twistRhoAut_of_ne j h12 h13, twistRhoAut_of_ne j h02 h03]
          · by_cases hk2 : k = strand j
            · subst hk2; rw [twistRhoAut_strand]
              simp only [map_mul, map_inv, twistSigmaAut_none]
              rw [twistSigmaAut_of_ne i h03.symm h13.symm,
                twistSigmaAut_of_ne i h02.symm h12.symm, twistRhoAut_strand]
            · by_cases hk3 : k = strandSucc j
              · subst hk3; rw [twistRhoAut_strandSucc j]
                simp only [map_mul, map_inv, twistSigmaAut_none]
                rw [twistSigmaAut_of_ne i h03.symm h13.symm,
                  twistSigmaAut_of_ne i h02.symm h12.symm, twistRhoAut_strandSucc j]
              · rw [twistRhoAut_of_ne j hk2 hk3, twistSigmaAut_of_ne i hk0 hk1,
                  twistRhoAut_of_ne j hk2 hk3])
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro o
      rcases o with _ | k
      · simp [twistSigmaAut_none, twistRhoAut_none]
      · change twistRhoAut i (twistRhoAut j (twistSigmaAut i (FreeGroup.of (some k)))) =
          twistSigmaAut j (twistRhoAut i (twistRhoAut j (FreeGroup.of (some k))))
        have hsj : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
        have h01 := strand_ne_strandSucc i
        have h02 := strand_ne_strandSucc_of_succ hij
        have h12 := strand_ne_strandSucc j
        have hssi_ssj : strandSucc i ≠ strandSucc j := hsj ▸ h12
        by_cases hk0 : k = strand i
        · subst hk0; rw [twistSigmaAut_strand, ← hsj, twistRhoAut_strand]
          simp only [map_mul, map_inv]
          rw [twistRhoAut_none, twistRhoAut_of_ne i h02.symm hssi_ssj.symm,
            twistRhoAut_of_ne j (hsj ▸ h01) h02, twistRhoAut_strand]
          simp only [map_mul, map_inv]
          rw [twistSigmaAut_none, ← hsj, twistSigmaAut_strand]
        · by_cases hk1 : k = strandSucc i
          · subst hk1
            have hri_ss : twistRhoAut j (FreeGroup.of (some (strandSucc i))) =
                FreeGroup.of none * FreeGroup.of (some (strandSucc j)) * (FreeGroup.of none)⁻¹ := by
              rw [← hsj]; exact twistRhoAut_strand j
            rw [twistSigmaAut_strandSucc i]; simp only [map_mul, map_inv]
            rw [hri_ss, twistRhoAut_of_ne j (hsj ▸ h01) h02]
            simp only [map_mul, map_inv, twistRhoAut_none]
            rw [twistRhoAut_of_ne i h02.symm hssi_ssj.symm, twistRhoAut_strand i]
            simp only [twistSigmaAut_none, twistSigmaAut_strandSucc j, hsj]
            group
          · by_cases hk2 : k = strandSucc j
            · subst hk2
              have hri_ss : twistRhoAut i (FreeGroup.of (some (strand j))) =
                  (FreeGroup.of none)⁻¹ * FreeGroup.of (some (strand i)) * FreeGroup.of none := by
                rw [hsj]; exact twistRhoAut_strandSucc i
              rw [twistSigmaAut_of_ne i hk0 hk1, twistRhoAut_strandSucc j]
              simp only [map_mul, map_inv, twistRhoAut_none, hri_ss]
              rw [twistSigmaAut_of_ne j (hsj ▸ h01) h02]
              simp only [twistSigmaAut_none]
            · rw [twistSigmaAut_of_ne i hk0 hk1, twistRhoAut_of_ne j (hsj ▸ hk1) hk2,
                twistRhoAut_of_ne i hk0 hk1, twistSigmaAut_of_ne j (hsj ▸ hk1) hk2])

private def truncOptionFinFour (n : ℕ) : Option (Fin n) → FreeGroup (Fin 4)
  | none => FreeGroup.of 3
  | some k =>
    if k.1 = 0 then FreeGroup.of 0
    else if k.1 = 1 then FreeGroup.of 1
    else FreeGroup.of 2

/-- For every `n ≥ 3`, the over-commute relation `(OC)` fails in `VirtualBraidGroup n`:
$\rho_0 \sigma_1 \sigma_0 \ne \sigma_1 \sigma_0 \rho_1$. -/
theorem not_oc_rel_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    rho (n := n) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩ ≠
      sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩ * rho ⟨1, by omega⟩ := by
  intro h
  set i₀ : Fin (n - 1) := ⟨0, by omega⟩
  set i₁ : Fin (n - 1) := ⟨1, by omega⟩
  have hk1 : (⟨1, by omega⟩ : Fin n) = strandSucc i₀ := Fin.ext (by simp [i₀])
  have hk1' : (⟨1, by omega⟩ : Fin n) = strand i₁ := Fin.ext (by simp [i₁])
  have hk2 : (⟨2, by omega⟩ : Fin n) = strandSucc i₁ := Fin.ext (by simp [i₁])
  let φ : FreeGroup (Option (Fin n)) →* FreeGroup (Fin 4) :=
    FreeGroup.lift (truncOptionFinFour n)
  have hev := congrArg
    (fun w : VirtualBraidGroup n ↦ φ (twistVirtualRep n w (FreeGroup.of (some (strandSucc i₀))))) h
  simp only [map_mul, MulAut.mul_apply, twistVirtualRep, lift_rho, lift_sigma] at hev
  have hs0_1 := twistSigmaAut_strandSucc i₀
  have hs1_1 : twistSigmaAut i₁ (FreeGroup.of (some (strandSucc i₀))) =
      FreeGroup.of (some (strandSucc i₁)) := by
    rw [← hk1, hk1']; exact twistSigmaAut_strand i₁
  have hs1_0 := twistSigmaAut_of_ne i₁ (k := strand i₀)
    (Fin.ne_of_val_ne (by simp [i₀, i₁])) (Fin.ne_of_val_ne (by simp [i₀, i₁]))
  have hr0_2 := twistRhoAut_of_ne i₀ (k := strandSucc i₁)
    (Fin.ne_of_val_ne (by simp [i₀, i₁])) (Fin.ne_of_val_ne (by simp [i₀, i₁]))
  have hr0_0 := twistRhoAut_strand i₀
  have hr1_1 : twistRhoAut i₁ (FreeGroup.of (some (strandSucc i₀))) =
      FreeGroup.of none * FreeGroup.of (some (strandSucc i₁)) * (FreeGroup.of none)⁻¹ := by
    rw [← hk1, hk1']; exact twistRhoAut_strand i₁
  have hs0_none := twistSigmaAut_none i₀
  have hs0_2 := twistSigmaAut_of_ne i₀ (k := strandSucc i₁)
    (Fin.ne_of_val_ne (by simp [i₀, i₁])) (Fin.ne_of_val_ne (by simp [i₀, i₁]))
  have hs1_none := twistSigmaAut_none i₁
  have hs1_2 := twistSigmaAut_strandSucc i₁
  change φ (twistRhoAut i₀ (twistSigmaAut i₁ (twistSigmaAut i₀
      (FreeGroup.of (some (strandSucc i₀)))))) =
    φ (twistSigmaAut i₁ (twistSigmaAut i₀ (twistRhoAut i₁
      (FreeGroup.of (some (strandSucc i₀)))))) at hev
  rw [hs0_1] at hev; simp only [map_mul, map_inv] at hev
  rw [hs1_1, hs1_0] at hev
  rw [hr0_2, hr0_0, hr1_1] at hev; simp only [map_mul, map_inv] at hev
  rw [hs0_none, hs0_2] at hev
  rw [hs1_none, hs1_2] at hev; simp only [map_mul, map_inv] at hev
  rw [← hk1, ← hk1', ← hk2] at hev
  simp only [φ, FreeGroup.lift_apply_of, truncOptionFinFour] at hev
  have hne : ((FreeGroup.of (2 : Fin 4))⁻¹ * FreeGroup.of 3 * FreeGroup.of 1 *
      (FreeGroup.of 3)⁻¹ * FreeGroup.of 2).toWord ≠
      (FreeGroup.of (3 : Fin 4) * (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 *
      (FreeGroup.of 3)⁻¹).toWord := by decide
  apply hne; exact congrArg FreeGroup.toWord (by simpa [mul_assoc] using hev)

/-- For every `n ≥ 3`, the welded quotient `toWeldedBraidGroup n` is not injective. -/
theorem not_injective_toWeldedBraidGroup {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Injective (toWeldedBraidGroup n) := by
  intro hinj
  apply not_oc_rel_of_three_le hn
  apply hinj
  simp only [map_mul, toWeldedBraidGroup_rho, toWeldedBraidGroup_sigma]
  exact WeldedBraidGroup.oc_rel (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl

/-- Non-vacuity witness: in `VirtualBraidGroup 3`, `sigma 0` differs from `rho 0`. -/
theorem sigma_ne_rho_three : sigma (0 : Fin (3 - 1)) ≠ rho (0 : Fin (3 - 1)) := by
  intro h
  have h1 := congrArg (fun w : VirtualBraidGroup 3 ↦ toWeldedBraidGroup 3 w) h
  rw [toWeldedBraidGroup_sigma, toWeldedBraidGroup_rho] at h1
  exact WeldedBraidGroup.sigma_ne_rho_three h1

/-- Every classical crossing generator `sigma i` is nontrivial in `VirtualBraidGroup n`. -/
theorem sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : sigma i ≠ 1 := by
  intro h
  have h1 := congrArg (fun b ↦ Multiplicative.toAdd (sigmaExponentSum n b)) h
  simp only [sigmaExponentSum_sigma, toAdd_ofAdd, map_one, toAdd_one] at h1
  exact one_ne_zero h1

/-- Every virtual crossing generator `rho i` is nontrivial in `VirtualBraidGroup n`. -/
theorem rho_ne_one {n : ℕ} (i : Fin (n - 1)) : rho i ≠ 1 := by
  intro h
  have h1 := congrArg (fun b ↦ permHom n b (strand i)) h
  rw [permHom_rho, map_one, Equiv.Perm.one_apply, transposition_apply_strand] at h1
  exact strand_ne_strandSucc i h1.symm

/-- Every virtual crossing generator `rho i` has exact order `2` in `VirtualBraidGroup n`. -/
theorem orderOf_rho {n : ℕ} (i : Fin (n - 1)) : orderOf (rho i) = 2 :=
  orderOf_eq_prime (by rw [pow_two, rho_mul_self]) (rho_ne_one i)

/-- Every classical generator `sigma i` differs from every virtual generator `rho j` in
`VirtualBraidGroup n`. -/
theorem sigma_ne_rho {n : ℕ} (i j : Fin (n - 1)) : sigma i ≠ rho j := by
  intro h
  have h1 := congrArg (fun b ↦ Multiplicative.toAdd (sigmaExponentSum n b)) h
  simp only [sigmaExponentSum_sigma, sigmaExponentSum_rho, toAdd_ofAdd, toAdd_one] at h1
  exact one_ne_zero h1

/-- Distinct generator indices give distinct classical crossings `sigma i` in
`VirtualBraidGroup n`. -/
theorem sigma_injective {n : ℕ} : Function.Injective (sigma (n := n)) := by
  intro i j hij
  exact transposition_injective (by simpa only [permHom_sigma] using congrArg (permHom n) hij)

/-- Distinct generator indices give distinct virtual crossings `rho i` in
`VirtualBraidGroup n`. -/
theorem rho_injective {n : ℕ} : Function.Injective (rho (n := n)) := by
  intro i j hij
  exact transposition_injective (by simpa only [permHom_rho] using congrArg (permHom n) hij)

/-- Every classical crossing generator `sigma i` has infinite order (`orderOf (sigma i) = 0`) in
`VirtualBraidGroup n`. -/
theorem orderOf_sigma_eq_zero {n : ℕ} (i : Fin (n - 1)) : orderOf (sigma i) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro k hk hpow
  have h1 := congrArg (fun b ↦ Multiplicative.toAdd (sigmaExponentSum n b)) hpow
  simp only [map_pow, sigmaExponentSum_sigma, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one,
    map_one, toAdd_one] at h1
  omega

end InjectivityAndNonVacuity

end VirtualBraidGroup

end Group

end PaperLib
