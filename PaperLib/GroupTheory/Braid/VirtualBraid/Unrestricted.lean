module

public import PaperLib.GroupTheory.Braid.VirtualBraid.Basic

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Unrestricted Virtual Braid Groups, Word Reversal, and Pure Generators

This module defines the $n$-strand unrestricted virtual braid group $UVB_n$
(`PaperLib.Group.UnrestrictedVirtualBraidGroup n`), introduced by Kauffman and Lambropoulou as the
quotient of $VB_n$ (and $WB_n$) by both the over-commute `(OC)` and under-commute `(UC)`
relations, and develops its canonical maps, word-reversal anti-automorphism, and elementary pure
generators:

1. **Presentation, universal property, and canonical maps**:
   `UnrestrictedVirtualBraidGroup`, `mk`, `sigma`, `rho`, `lift`, `hom_ext`, `gen_induction_on`,
   `oc_rel`, `uc_rel`, `ofBraid` ($\eta$), `ofWelded`, `ofVirtual`, `permHom` ($\pi_{UVP}$),
   `ofPerm` ($\iota$), `pureSubgroup` ($UVP_n$), and the word-reversal anti-homomorphism
   `reverseOp`.
2. **Elementary pure generators $\lambda_{i,j}$ and pairwise commutation**:
   `lambda i j hij` with adjacent formulas $\lambda_{i, i+1} = \rho_i \sigma_i^{-1}$,
   $\lambda_{i+1, i} = \sigma_i^{-1} \rho_i$, relation to welded generators
   `ofWelded_chi_inv_eq_lambda`, permutation conjugation `ofPerm_mul_lambda_mul_ofPerm_inv`,
   word reversal `reverseOp_lambda`, and pairwise commutation `commute_lambda_of_ne` whenever
   $\{i, j\} \ne \{k, l\}$.

## Main declarations

- `PaperLib.Group.UnrestrictedVirtualBraidGroup.relSet`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.relNormal`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.mk`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.sigma`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.rho`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.lift`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.hom_ext`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.gen_induction_on`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.oc_rel`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.uc_rel`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.ofBraid`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.ofWelded`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.ofVirtual`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.ofVirtual_surjective`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.permHom`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.ofPerm`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.pureSubgroup`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.reverseOp`.
- `PaperLib.Group.UnrestrictedVirtualBraidGroup.lambda`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.lambda_adjacent_lt`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.lambda_adjacent_gt`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.ofWelded_chi_inv_eq_lambda`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.lambda_mem_pureSubgroup`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.ofPerm_mul_lambda_mul_ofPerm_inv`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.reverseOp_lambda`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.commute_lambda_of_ne`.

## References

- L. H. Kauffman and S. Lambropoulou, *Virtual braids and the L-move*,
  J. Knot Theory Ramifications 15 (2006), 773–811, doi:10.1142/s0218216506004750.
- V. G. Bardakov, P. Bellingeri, and C. Damiani,
  *Unrestricted virtual braids, fused links and other quotients of virtual braid groups*,
  J. Knot Theory Ramifications 24 (2015), 1550063, doi:10.1142/s0218216515500637.
- C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics, Springer (2008),
  doi:10.1007/978-0-387-68548-9.
-/

public section

namespace PaperLib

open TauCeti.BraidGroup

namespace Group

/-! ### 1. Presentation, Universal Property, and Canonical Maps of `UVB_n` -/

namespace UnrestrictedVirtualBraidGroup

section Presentation

/-- Defining relator set of the unrestricted virtual braid group $UVB_n$: the seven virtual braid
relation families plus the over-commute `(OC)` and under-commute `(UC)` relations. -/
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
        (∃ (i j : Fin (n - 1)), i.1 + 1 = j.1 ∧ x = r i * r j * s i * (s j * r i * r j)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.1 + 1 = j.1 ∧ x = r i * s j * s i * (s j * s i * r j)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.1 + 1 = j.1 ∧ x = r j * s i * s j * (s i * s j * r i)⁻¹) }

/-- Normal closure of `relSet n` in `FreeGroup (VirtualBraidGen n)`. -/
def relNormal (n : ℕ) : Subgroup (FreeGroup (VirtualBraidGen n)) :=
  Subgroup.normalClosure (relSet n)

/-- Definitional formula for `relNormal n`. -/
lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `relNormal n` in `FreeGroup (VirtualBraidGen n)`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := Subgroup.normalClosure_normal

end Presentation

end UnrestrictedVirtualBraidGroup

/-- The $n$-strand unrestricted virtual braid group $UVB_n$, defined as the quotient of
`FreeGroup (VirtualBraidGen n)` by `UnrestrictedVirtualBraidGroup.relNormal n`. -/
abbrev UnrestrictedVirtualBraidGroup (n : ℕ) : Type :=
  FreeGroup (VirtualBraidGen n) ⧸ UnrestrictedVirtualBraidGroup.relNormal n

namespace UnrestrictedVirtualBraidGroup

section Basic

/-- Canonical quotient homomorphism
`FreeGroup (VirtualBraidGen n) →* UnrestrictedVirtualBraidGroup n`. -/
def mk (n : ℕ) : FreeGroup (VirtualBraidGen n) →* UnrestrictedVirtualBraidGroup n :=
  QuotientGroup.mk' (relNormal n)

/-- Definitional formula for `mk n`. -/
lemma mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) := (rfl)

/-- The quotient projection `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- An element of `FreeGroup (VirtualBraidGen n)` vanishes in `UnrestrictedVirtualBraidGroup n`
iff it lies in `relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {x : FreeGroup (VirtualBraidGen n)} :
    mk n x = 1 ↔ x ∈ relNormal n := QuotientGroup.eq_one_iff x

/-- Quotient induction principle for `UnrestrictedVirtualBraidGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : UnrestrictedVirtualBraidGroup n → Prop}
    (w : UnrestrictedVirtualBraidGroup n)
    (h : ∀ x : FreeGroup (VirtualBraidGen n), P (mk n x)) : P w := Quotient.inductionOn' w h

/-- The `i`-th classical braid generator $\sigma_i \in UVB_n$. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : UnrestrictedVirtualBraidGroup n :=
  mk n (FreeGroup.of (.sigma i))

/-- Definitional formula for `sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = mk n (FreeGroup.of (.sigma i)) := (rfl)

/-- The `i`-th virtual crossing generator $\rho_i \in UVB_n$. -/
def rho {n : ℕ} (i : Fin (n - 1)) : UnrestrictedVirtualBraidGroup n :=
  mk n (FreeGroup.of (.rho i))

/-- Definitional formula for `rho i`. -/
lemma rho_def {n : ℕ} (i : Fin (n - 1)) : rho i = mk n (FreeGroup.of (.rho i)) := (rfl)

/-- Generator induction principle for `UnrestrictedVirtualBraidGroup n`. -/
theorem gen_induction_on {n : ℕ} {P : UnrestrictedVirtualBraidGroup n → Prop}
    (w : UnrestrictedVirtualBraidGroup n)
    (one : P 1) (sigma : ∀ i : Fin (n - 1), P (UnrestrictedVirtualBraidGroup.sigma i))
    (rho : ∀ i : Fin (n - 1), P (UnrestrictedVirtualBraidGroup.rho i))
    (mul : ∀ a b : UnrestrictedVirtualBraidGroup n, P a → P b → P (a * b))
    (inv : ∀ a : UnrestrictedVirtualBraidGroup n, P a → P a⁻¹) : P w := by
  induction w with | h x =>
  induction x using FreeGroup.induction_on with
  | one => simpa only [map_one] using one
  | of g => cases g with | sigma i => exact sigma i | rho i => exact rho i
  | inv_of g =>
    rw [map_inv]; cases g with | sigma i => exact inv _ (sigma i) | rho i => exact inv _ (rho i)
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

/-- Universal property of `UnrestrictedVirtualBraidGroup n`: families `fs fr : Fin (n - 1) → G`
satisfying the virtual braid, `(OC)`, and `(UC)` relations induce a unique group homomorphism
`UnrestrictedVirtualBraidGroup n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (hss_comm : ∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 → fs i * fs j = fs j * fs i)
    (hss_braid : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fs i * fs j * fs i = fs j * fs i * fs j)
    (hrr_self : ∀ i : Fin (n - 1), fr i * fr i = 1)
    (hrr_comm : ∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 → fr i * fr j = fr j * fr i)
    (hrr_braid : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fr i * fr j * fr i = fr j * fr i * fr j)
    (hsr_comm : ∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 → fs i * fr j = fr j * fs i)
    (hmixed : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fr i * fr j * fs i = fs j * fr i * fr j)
    (hoc : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fr i * fs j * fs i = fs j * fs i * fr j)
    (huc : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fr j * fs i * fs j = fs i * fs j * fr i) :
    UnrestrictedVirtualBraidGroup n →* G :=
  let φ : FreeGroup (VirtualBraidGen n) →* G :=
    FreeGroup.lift fun g ↦ match g with | .sigma i => fs i | .rho i => fr i
  QuotientGroup.lift (relNormal n) φ fun x hx ↦ by
    have hle : relNormal n ≤ φ.ker := by
      rw [relNormal_def]; refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rcases hy with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ |
        ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
        ⟨i, j, hij, rfl⟩ <;>
        simp only [φ, map_mul, map_inv, FreeGroup.lift_apply_of]
      · exact mul_inv_eq_one.mpr (hss_comm hij)
      · exact mul_inv_eq_one.mpr (hss_braid hij)
      · exact hrr_self i
      · exact mul_inv_eq_one.mpr (hrr_comm hij)
      · exact mul_inv_eq_one.mpr (hrr_braid hij)
      · exact mul_inv_eq_one.mpr (hsr_comm hij)
      · exact mul_inv_eq_one.mpr (hmixed hij)
      · exact mul_inv_eq_one.mpr (hoc hij)
      · exact mul_inv_eq_one.mpr (huc hij)
    exact hle hx

/-- Evaluating `lift` on a quotient class `mk n x`. -/
@[simp] theorem lift_mk {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9) (x : FreeGroup (VirtualBraidGen n)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 h8 h9 (mk n x) =
      FreeGroup.lift (fun g ↦ match g with | .sigma i => fs i | .rho i => fr i) x := (rfl)

/-- Evaluating `lift` on a classical generator `sigma i` gives `fs i`. -/
@[simp, grind =] theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9) (i : Fin (n - 1)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 h8 h9 (sigma i) = fs i := by
  rw [sigma_def, lift_mk, FreeGroup.lift_apply_of]

/-- Evaluating `lift` on a virtual generator `rho i` gives `fr i`. -/
@[simp, grind =] theorem lift_rho {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9) (i : Fin (n - 1)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 h8 h9 (rho i) = fr i := by
  rw [rho_def, lift_mk, FreeGroup.lift_apply_of]

/-- Two group homomorphisms out of `UnrestrictedVirtualBraidGroup n` agree if they agree on all
`sigma i` and all `rho i`. -/
@[ext] theorem hom_ext {n : ℕ} {G : Type*} [Group G]
    {φ ψ : UnrestrictedVirtualBraidGroup n →* G}
    (hs : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i))
    (hr : ∀ i : Fin (n - 1), φ (rho i) = ψ (rho i)) : φ = ψ := by
  apply MonoidHom.ext; intro w; induction w using gen_induction_on with
  | one => rw [map_one, map_one] | sigma i => exact hs i | rho i => exact hr i
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb] | inv a ha => rw [map_inv, map_inv, ha]

private lemma eq_of_mul_inv_mem_relSet {n : ℕ} {a b : FreeGroup (VirtualBraidGen n)}
    (h : a * b⁻¹ ∈ relSet n) : mk n a = mk n b := by
  apply eq_of_mul_inv_eq_one; rw [← map_inv, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure h

/-- Distant classical crossings commute in `UnrestrictedVirtualBraidGroup n`. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * sigma j = sigma j * sigma i :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inl ⟨i, j, by omega, rfl⟩))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inl ⟨j, i, by omega, rfl⟩)).symm)

/-- Adjacent classical crossings satisfy the braid relation in `UnrestrictedVirtualBraidGroup n`. -/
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

/-- Distant virtual crossings commute in `UnrestrictedVirtualBraidGroup n`. -/
theorem rho_mul_rho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : rho i * rho j = rho j * rho i :=
  h.elim
    (fun hij ↦ eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩)))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, by omega, rfl⟩))))).symm)

/-- Adjacent virtual crossings satisfy the braid relation in `UnrestrictedVirtualBraidGroup n`. -/
theorem rho_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    rho i * rho j * rho i = rho j * rho i * rho j :=
  h.elim
    (fun hij ↦ eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, hji, rfl⟩)))))).symm)

/-- Distant classical and virtual crossings commute in `UnrestrictedVirtualBraidGroup n`. -/
theorem sigma_mul_rho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * rho j = rho j * sigma i :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩))))))

/-- Mixed relation $\rho_i \rho_j \sigma_i = \sigma_j \rho_i \rho_j$ for `i.1 + 1 = j.1`. -/
theorem mixed_rel {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho i * rho j * sigma i = sigma j * rho i * rho j :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl⟩)))))))

/-- Over-commute `(OC)` relation $\rho_i \sigma_j \sigma_i = \sigma_j \sigma_i \rho_j$ for
`i.1 + 1 = j.1`. -/
theorem oc_rel {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho i * sigma j * sigma i = sigma j * sigma i * rho j :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl⟩))))))))

/-- Under-commute `(UC)` relation $\rho_j \sigma_i \sigma_j = \sigma_i \sigma_j \rho_i$ for
`i.1 + 1 = j.1`. -/
theorem uc_rel {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho j * sigma i * sigma j = sigma i * sigma j * rho i :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, h, rfl⟩))))))))

private lemma subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Subsingleton (UnrestrictedVirtualBraidGroup n) := by
  refine ⟨fun a b ↦ ?_⟩
  have h1 : ∀ w : UnrestrictedVirtualBraidGroup n, w = 1 := fun w ↦ by
    induction w using gen_induction_on with
    | one => rfl | sigma i => exact absurd i.2 (by omega) | rho i => exact absurd i.2 (by omega)
    | mul x y hx hy => rw [hx, hy, mul_one] | inv x hx => rw [hx, inv_one]
  rw [h1 a, h1 b]

/-- On zero strands, `UnrestrictedVirtualBraidGroup 0` is a subsingleton. -/
theorem subsingleton_zero : Subsingleton (UnrestrictedVirtualBraidGroup 0) :=
  subsingleton_of_le_one (by omega)

/-- On one strand, `UnrestrictedVirtualBraidGroup 1` is a subsingleton. -/
theorem subsingleton_one : Subsingleton (UnrestrictedVirtualBraidGroup 1) :=
  subsingleton_of_le_one (by omega)

end Basic

/-! ### 2. Canonical Homomorphisms, Pure Subgroup, and Word Reversal -/

section Homomorphisms

/-- Canonical homomorphism $\eta : B_n \to UVB_n$ sending `TauCeti.BraidGroup.sigma i ↦ sigma i`. -/
def ofBraid (n : ℕ) : TauCeti.BraidGroup n →* UnrestrictedVirtualBraidGroup n :=
  TauCeti.BraidGroup.lift sigma (fun h ↦ sigma_mul_sigma_comm h) (fun h ↦ sigma_braid h)

/-- Evaluating `ofBraid n` on `TauCeti.BraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraid n (TauCeti.BraidGroup.sigma i) = sigma i := by
  rw [ofBraid, TauCeti.BraidGroup.lift_sigma]

/-- Canonical quotient homomorphism `WeldedBraidGroup n →* UnrestrictedVirtualBraidGroup n`. -/
def ofWelded (n : ℕ) : WeldedBraidGroup n →* UnrestrictedVirtualBraidGroup n :=
  WeldedBraidGroup.lift sigma rho
    (fun {i j} h ↦ sigma_mul_sigma_comm (Or.inl (by omega)))
    (fun {i j} h ↦ sigma_braid (Or.inl h))
    rho_mul_self
    (fun {i j} h ↦ rho_mul_rho_comm (Or.inl (by omega)))
    (fun {i j} h ↦ rho_braid (Or.inl h))
    (fun {i j} h ↦
      sigma_mul_rho_comm (h.elim (fun h1 ↦ Or.inl (by omega)) (fun h2 ↦ Or.inr (by omega))))
    (fun {i j} h ↦ mixed_rel h)
    (fun {i j} h ↦ oc_rel h)

/-- Evaluating `ofWelded n` on `WeldedBraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofWelded_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofWelded n (WeldedBraidGroup.sigma i) = sigma i := by rw [ofWelded, WeldedBraidGroup.lift_sigma]

/-- Evaluating `ofWelded n` on `WeldedBraidGroup.rho i` gives `rho i`. -/
@[simp, grind =] theorem ofWelded_rho {n : ℕ} (i : Fin (n - 1)) :
    ofWelded n (WeldedBraidGroup.rho i) = rho i := by rw [ofWelded, WeldedBraidGroup.lift_rho]

/-- `ofWelded n` is surjective. -/
theorem ofWelded_surjective (n : ℕ) : Function.Surjective (ofWelded n) := by
  intro w
  induction w using gen_induction_on with
  | one => exact ⟨1, map_one _⟩
  | sigma i => exact ⟨WeldedBraidGroup.sigma i, ofWelded_sigma i⟩
  | rho i => exact ⟨WeldedBraidGroup.rho i, ofWelded_rho i⟩
  | mul a b ha hb =>
    rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x * y, map_mul _ _ _⟩
  | inv a ha => rcases ha with ⟨x, rfl⟩; exact ⟨x⁻¹, map_inv _ _⟩

/-- Canonical quotient homomorphism `VirtualBraidGroup n →* UnrestrictedVirtualBraidGroup n`. -/
def ofVirtual (n : ℕ) : VirtualBraidGroup n →* UnrestrictedVirtualBraidGroup n :=
  (ofWelded n).comp (VirtualBraidGroup.toWeldedBraidGroup n)

/-- Evaluating `ofVirtual n` on `VirtualBraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofVirtual_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofVirtual n (VirtualBraidGroup.sigma i) = sigma i := by
  rw [ofVirtual, MonoidHom.comp_apply, VirtualBraidGroup.toWeldedBraidGroup_sigma, ofWelded_sigma]

/-- Evaluating `ofVirtual n` on `VirtualBraidGroup.rho i` gives `rho i`. -/
@[simp, grind =] theorem ofVirtual_rho {n : ℕ} (i : Fin (n - 1)) :
    ofVirtual n (VirtualBraidGroup.rho i) = rho i := by
  rw [ofVirtual, MonoidHom.comp_apply, VirtualBraidGroup.toWeldedBraidGroup_rho, ofWelded_rho]

/-- `ofVirtual n` is surjective. -/
theorem ofVirtual_surjective (n : ℕ) : Function.Surjective (ofVirtual n) :=
  (ofWelded_surjective n).comp (VirtualBraidGroup.toWeldedBraidGroup_surjective n)

/-- `ofWelded n` intertwines `WeldedBraidGroup.ofBraid n` with `ofBraid n`. -/
@[simp] theorem ofWelded_ofBraid (n : ℕ) :
    (ofWelded n).comp (WeldedBraidGroup.ofBraid n) = ofBraid n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, WeldedBraidGroup.ofBraid_sigma, ofWelded_sigma, ofBraid_sigma]

/-- Strand-permutation homomorphism $\pi_{UVP} : UVB_n \to \mathfrak{S}_n$ sending both
`sigma i` and `rho i` to `transposition i`. -/
def permHom (n : ℕ) : UnrestrictedVirtualBraidGroup n →* Equiv.Perm (Fin n) :=
  lift transposition transposition
    (fun {i j} h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun {i j} h ↦ transposition_braid (Or.inl h)) transposition_mul_self
    (fun {i j} h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun {i j} h ↦ transposition_braid (Or.inl h))
    (fun {i j} h ↦ transposition_mul_transposition_comm (by omega))
    (fun {i j} h ↦ transposition_braid (Or.inl h))
    (fun {i j} h ↦ transposition_braid (Or.inl h))
    (fun {i j} h ↦ transposition_braid (Or.inr h))

/-- Evaluating `permHom n` on `sigma i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    permHom n (sigma i) = transposition i := by rw [permHom, lift_sigma]

/-- Evaluating `permHom n` on `rho i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_rho {n : ℕ} (i : Fin (n - 1)) :
    permHom n (rho i) = transposition i := by rw [permHom, lift_rho]

/-- `permHom n` restricts along `ofBraid n` to `TauCeti.BraidGroup.permHom n`. -/
@[simp] theorem permHom_ofBraid (n : ℕ) :
    (permHom n).comp (ofBraid n) = TauCeti.BraidGroup.permHom n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, permHom_sigma, TauCeti.BraidGroup.permHom_sigma]

/-- `permHom n` restricts along `ofWelded n` to `WeldedBraidGroup.permHom n`. -/
@[simp] theorem permHom_ofWelded (n : ℕ) :
    (permHom n).comp (ofWelded n) = WeldedBraidGroup.permHom n :=
  WeldedBraidGroup.hom_ext
    (fun i ↦ by rw [MonoidHom.comp_apply, ofWelded_sigma, permHom_sigma,
      WeldedBraidGroup.permHom_sigma])
    (fun i ↦ by rw [MonoidHom.comp_apply, ofWelded_rho, permHom_rho,
      WeldedBraidGroup.permHom_rho])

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

/-- Canonical section $\iota : \mathfrak{S}_n \to UVB_n$ sending `transposition i ↦ rho i`. -/
noncomputable def ofPerm (n : ℕ) : Equiv.Perm (Fin n) →* UnrestrictedVirtualBraidGroup n :=
  (TauCeti.permCoxeterSystem n).lift ⟨rho, isLiftable_rho n⟩

/-- Evaluating `ofPerm n` on `transposition i` gives `rho i`. -/
@[simp, grind =] theorem ofPerm_transposition {n : ℕ} (i : Fin (n - 1)) :
    ofPerm n (transposition i) = rho i := by
  rw [ofPerm, ← TauCeti.permCoxeterSystem_simple i]
  exact CoxeterSystem.lift_apply_simple (TauCeti.permCoxeterSystem n) (isLiftable_rho n) i

/-- `ofWelded n` intertwines `WeldedBraidGroup.ofPerm n` with `ofPerm n`. -/
@[simp] theorem ofWelded_ofPerm (n : ℕ) :
    (ofWelded n).comp (WeldedBraidGroup.ofPerm n) = ofPerm n :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple,
      WeldedBraidGroup.ofPerm_transposition, ofWelded_rho, ofPerm_transposition]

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

/-- The pure unrestricted virtual braid subgroup $UVP_n = \ker(\pi_{UVP}) \trianglelefteq UVB_n$. -/
def pureSubgroup (n : ℕ) : Subgroup (UnrestrictedVirtualBraidGroup n) := (permHom n).ker

/-- `pureSubgroup n` is normal in `UnrestrictedVirtualBraidGroup n`. -/
instance instNormalPureSubgroup (n : ℕ) : (pureSubgroup n).Normal :=
  (permHom n).normal_ker

/-- Membership in `pureSubgroup n` is triviality of the induced strand permutation. -/
@[simp, grind =] theorem mem_pureSubgroup_iff {n : ℕ} {w : UnrestrictedVirtualBraidGroup n} :
    w ∈ pureSubgroup n ↔ permHom n w = 1 := MonoidHom.mem_ker

private lemma mixed_rel_rev {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigma i * rho j * rho i = rho j * rho i * sigma j := by
  calc sigma i * rho j * rho i
      = (rho j * rho i) * (rho i * rho j * sigma i) * (rho j * rho i) := by
        have h1 : (rho j * rho i) * (rho i * rho j * sigma i) = sigma i := by
          calc (rho j * rho i) * (rho i * rho j * sigma i)
              = rho j * (rho i * rho i) * rho j * sigma i := by group
            _ = (rho j * rho j) * sigma i := by rw [rho_mul_self, mul_one]
            _ = sigma i := by rw [rho_mul_self, one_mul]
        rw [h1]; group
    _ = (rho j * rho i) * (sigma j * rho i * rho j) * (rho j * rho i) := by rw [mixed_rel h]
    _ = rho j * rho i * sigma j * rho i * (rho j * rho j) * rho i := by group
    _ = rho j * rho i * sigma j * (rho i * rho i) := by rw [rho_mul_self, mul_one]; group
    _ = rho j * rho i * sigma j := by rw [rho_mul_self, mul_one]

/-- Word-reversal anti-homomorphism `UVB_n →* (UVB_n)ᵐᵒᵖ` sending `sigma i ↦ op (sigma i)` and
`rho i ↦ op (rho i)`. -/
def reverseOp (n : ℕ) :
    UnrestrictedVirtualBraidGroup n →* (UnrestrictedVirtualBraidGroup n)ᵐᵒᵖ :=
  lift (fun i ↦ MulOpposite.op (sigma i)) (fun i ↦ MulOpposite.op (rho i))
    (fun {i j} h ↦ by
      simp only [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (sigma_mul_sigma_comm (Or.inl (by omega))).symm)
    (fun {i j} h ↦ by
      simp only [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (by simpa only [mul_assoc] using sigma_braid (Or.inl h)))
    (fun i ↦ by simp only [← MulOpposite.op_mul, rho_mul_self, MulOpposite.op_one])
    (fun {i j} h ↦ by
      simp only [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (rho_mul_rho_comm (Or.inl (by omega))).symm)
    (fun {i j} h ↦ by
      simp only [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (by simpa only [mul_assoc] using rho_braid (Or.inl h)))
    (fun {i j} h ↦ by
      simp only [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op
        (sigma_mul_rho_comm (h.elim (fun h1 ↦ Or.inl (by omega))
          (fun h2 ↦ Or.inr (by omega)))).symm)
    (fun {i j} h ↦ by
      simp only [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (by simpa only [mul_assoc] using mixed_rel_rev h))
    (fun {i j} h ↦ by
      simp only [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (by simpa only [mul_assoc] using (uc_rel h).symm))
    (fun {i j} h ↦ by
      simp only [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (by simpa only [mul_assoc] using (oc_rel h).symm))

/-- Evaluating `reverseOp n` on `sigma i` gives `MulOpposite.op (sigma i)`. -/
@[simp, grind =] theorem reverseOp_sigma {n : ℕ} (i : Fin (n - 1)) :
    reverseOp n (sigma i) = MulOpposite.op (sigma i) := by rw [reverseOp, lift_sigma]

/-- Evaluating `reverseOp n` on `rho i` gives `MulOpposite.op (rho i)`. -/
@[simp, grind =] theorem reverseOp_rho {n : ℕ} (i : Fin (n - 1)) :
    reverseOp n (rho i) = MulOpposite.op (rho i) := by rw [reverseOp, lift_rho]

/-- Evaluating `reverseOp n` on `ofPerm n π` gives `MulOpposite.op (ofPerm n π⁻¹)`. -/
@[simp, grind =] theorem reverseOp_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    reverseOp n (ofPerm n π) = MulOpposite.op (ofPerm n π⁻¹) := by
  let ψ : Equiv.Perm (Fin n) →* (UnrestrictedVirtualBraidGroup n)ᵐᵒᵖ :=
    { toFun := fun s ↦ MulOpposite.op (ofPerm n s⁻¹)
      map_one' := by simp
      map_mul' := fun s t ↦ by simp [mul_inv_rev] }
  have h : (reverseOp n).comp (ofPerm n) = ψ :=
    (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
      simp only [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple, ofPerm_transposition,
        reverseOp_rho, ψ, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [inv_eq_of_mul_eq_one_right (transposition_mul_self i), ofPerm_transposition]
  exact DFunLike.congr_fun h π

end Homomorphisms

/-! ### 3. Pure Unrestricted Generators `lambda` and Pairwise Commutation -/

section PureGenerators

private def rhoAsc (n a k : ℕ) (hk : a + k ≤ n - 1) : UnrestrictedVirtualBraidGroup n :=
  ((List.finRange k).map fun t ↦ rho ⟨a + t.1, by omega⟩).prod

private def rhoDesc (n a k : ℕ) (hk : a + k ≤ n - 1) : UnrestrictedVirtualBraidGroup n :=
  ((List.finRange k).reverse.map fun t ↦ rho ⟨a + t.1, by omega⟩).prod

private lemma rhoAsc_zero {n a : ℕ} (ha : a + 0 ≤ n - 1) : rhoAsc n a 0 ha = 1 := rfl

private lemma rhoDesc_zero {n a : ℕ} (ha : a + 0 ≤ n - 1) : rhoDesc n a 0 ha = 1 := rfl

private lemma rhoAsc_eq_of_eq {n a k₁ k₂ : ℕ} (hk₁ : a + k₁ ≤ n - 1) (hk₂ : a + k₂ ≤ n - 1)
    (h : k₁ = k₂) : rhoAsc n a k₁ hk₁ = rhoAsc n a k₂ hk₂ := by subst h; rfl

private lemma rhoDesc_eq_of_eq {n a k₁ k₂ : ℕ} (hk₁ : a + k₁ ≤ n - 1) (hk₂ : a + k₂ ≤ n - 1)
    (h : k₁ = k₂) : rhoDesc n a k₁ hk₁ = rhoDesc n a k₂ hk₂ := by subst h; rfl

private lemma rhoAsc_succ_right {n a k : ℕ} (hk : a + (k + 1) ≤ n - 1) :
    rhoAsc n a (k + 1) hk = rhoAsc n a k (by omega) * rho ⟨a + k, by omega⟩ := by
  simp [rhoAsc, List.finRange_succ_last, List.map_map, Function.comp_def]

private lemma rhoDesc_eq_inv_rhoAsc {n a k : ℕ} (hk : a + k ≤ n - 1) :
    rhoDesc n a k hk = (rhoAsc n a k hk)⁻¹ := by
  unfold rhoDesc rhoAsc
  have hgen : ∀ l : List (Fin k),
      (l.reverse.map fun t ↦ rho (n := n) ⟨a + t.1, by omega⟩).prod =
        ((l.map fun t ↦ rho (n := n) ⟨a + t.1, by omega⟩).prod)⁻¹ := fun l ↦ by
    induction l with | nil => simp | cons x t ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, List.map_cons, List.prod_cons, mul_inv_rev, ih, rho_inv]
  exact hgen _

private lemma rhoAsc_eq_ofPerm {n a k : ℕ} (hk : a + k ≤ n - 1) :
    rhoAsc n a k hk = ofPerm n (permHom n (rhoAsc n a k hk)) := by
  unfold rhoAsc; rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1; exact List.map_congr_left fun t _ ↦ by simp [Function.comp_def]

private lemma permHom_rhoAsc_apply_right {n a k : ℕ} (hn : 1 ≤ n) (hk : a + k ≤ n - 1) :
    permHom n (rhoAsc n a k hk) ⟨a + k, by omega⟩ = ⟨a, by omega⟩ := by
  induction k with
  | zero => rw [rhoAsc_zero, map_one, Equiv.Perm.one_apply]; rfl
  | succ k ih =>
    rw [rhoAsc_succ_right hk, map_mul, Equiv.Perm.mul_apply, permHom_rho]
    have ht : transposition (n := n) ⟨a + k, by omega⟩ ⟨a + (k + 1), by omega⟩ =
        ⟨a + k, by omega⟩ := by ext; rw [val_transposition_apply]; simp [Nat.add_assoc]
    rw [ht]; exact ih (by omega)

private lemma permHom_rhoAsc_apply_outside {n a k : ℕ} (hk : a + k ≤ n - 1) {x : Fin n}
    (hx : x.1 < a ∨ a + k < x.1) : permHom n (rhoAsc n a k hk) x = x := by
  unfold rhoAsc; rw [map_list_prod, List.map_map]
  have hgen : ∀ l : List (Fin k),
      (l.map fun t ↦ permHom n (rho ⟨a + t.1, by omega⟩)).prod x = x := fun l ↦ by
    induction l with | nil => simp | cons t ts ih =>
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, permHom_rho]
      have ht := t.2; ext; rw [val_transposition_apply]; simp only; split_ifs <;> omega
  exact hgen _

/-- Elementary pure unrestricted virtual braid generator $\lambda_{i,j} \in UVP_n$ (0-indexed):
for $i < j$, $\lambda_{i,j} = (\rho_{j-1} \cdots \rho_{i+1})(\rho_i \sigma_i^{-1})
(\rho_{i+1} \cdots \rho_{j-1})$;
for $j < i$, $\lambda_{i,j} = (\rho_{i-1} \cdots \rho_{j+1})(\sigma_j^{-1} \rho_j)
(\rho_{j+1} \cdots \rho_{i-1})$. -/
def lambda {n : ℕ} (i j : Fin n) (hij : i ≠ j) : UnrestrictedVirtualBraidGroup n :=
  if h : i < j then
    rhoDesc n (i.1 + 1) (j.1 - 1 - i.1) (by omega) *
      (rho ⟨i.1, by omega⟩ * (sigma ⟨i.1, by omega⟩)⁻¹) *
      rhoAsc n (i.1 + 1) (j.1 - 1 - i.1) (by omega)
  else
    have hji : j < i := lt_of_le_of_ne (not_lt.mp h) hij.symm
    rhoDesc n (j.1 + 1) (i.1 - 1 - j.1) (by omega) *
      ((sigma ⟨j.1, by omega⟩)⁻¹ * rho ⟨j.1, by omega⟩) *
      rhoAsc n (j.1 + 1) (i.1 - 1 - j.1) (by omega)

/-- Adjacent forward generator $\lambda_{i, i+1} = \rho_i \sigma_i^{-1}$. -/
theorem lambda_adjacent_lt {n : ℕ} (i : Fin (n - 1))
    (h : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩) :
    lambda ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ h = rho i * (sigma i)⁻¹ := by
  have hlt : (⟨i.1, by omega⟩ : Fin n) < ⟨i.1 + 1, by omega⟩ := Fin.lt_def.mpr (by simp)
  rw [lambda]; simp only [hlt, ↓reduceDIte]
  rw [rhoDesc_eq_of_eq _ (by omega) (show i.1 + 1 - 1 - i.1 = 0 by omega), rhoDesc_zero,
    rhoAsc_eq_of_eq _ (by omega) (show i.1 + 1 - 1 - i.1 = 0 by omega), rhoAsc_zero,
    one_mul, mul_one]

/-- Adjacent backward generator $\lambda_{i+1, i} = \sigma_i^{-1} \rho_i$. -/
theorem lambda_adjacent_gt {n : ℕ} (i : Fin (n - 1))
    (h : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ ⟨i.1, by omega⟩) :
    lambda ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ h = (sigma i)⁻¹ * rho i := by
  have hnot : ¬ ((⟨i.1 + 1, by omega⟩ : Fin n) < ⟨i.1, by omega⟩) := by rw [Fin.lt_def]; simp
  rw [lambda]; simp only [hnot, ↓reduceDIte]
  rw [rhoDesc_eq_of_eq _ (by omega) (show i.1 + 1 - 1 - i.1 = 0 by omega), rhoDesc_zero,
    rhoAsc_eq_of_eq _ (by omega) (show i.1 + 1 - 1 - i.1 = 0 by omega), rhoAsc_zero,
    one_mul, mul_one]

/-- In `UnrestrictedVirtualBraidGroup n`, `lambda i j hij` equals the image of the inverse welded
pure generator `(WeldedBraidGroup.chi i j hij)⁻¹`. -/
theorem ofWelded_chi_inv_eq_lambda {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ofWelded n (WeldedBraidGroup.chi i j hij)⁻¹ = lambda i j hij := by
  have hbase_lt : ∀ r : Fin (n - 1),
      ofWelded n (WeldedBraidGroup.chi ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩
        (Fin.ne_of_val_ne (by simp)))⁻¹ = rho r * (sigma r)⁻¹ := fun r ↦ by
    rw [map_inv, WeldedBraidGroup.chi_adjacent_lt r, map_mul, ofWelded_sigma, ofWelded_rho,
      mul_inv_rev, rho_inv]
  have hbase_gt : ∀ r : Fin (n - 1),
      ofWelded n (WeldedBraidGroup.chi ⟨r.1 + 1, by omega⟩ ⟨r.1, by omega⟩
        (Fin.ne_of_val_ne (by simp)))⁻¹ = (sigma r)⁻¹ * rho r := fun r ↦ by
    rw [map_inv, WeldedBraidGroup.chi_adjacent_gt r, map_mul, ofWelded_rho, ofWelded_sigma,
      mul_inv_rev, rho_inv]
  by_cases hlt : i < j
  · let u := rhoAsc n (i.1 + 1) (j.1 - 1 - i.1) (by omega)
    let π := (permHom n u)⁻¹
    have hu : u = ofPerm n (permHom n u) := rhoAsc_eq_ofPerm (by omega)
    have hπi : π i = i := by
      dsimp only [π]; rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      exact (permHom_rhoAsc_apply_outside (by omega) (Or.inl (by omega))).symm
    have hπi1 : π ⟨i.1 + 1, by omega⟩ = j := by
      dsimp only [π]; rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      have hj : j = ⟨i.1 + 1 + (j.1 - 1 - i.1), by have := j.2; omega⟩ :=
        Fin.ext (by simp; omega)
      exact ((congrArg (permHom n u) hj).trans
        (permHom_rhoAsc_apply_right (by omega) (by omega))).symm
    have hconj := congrArg (ofWelded n)
      (congrArg Inv.inv (WeldedBraidGroup.ofPerm_mul_chi_mul_ofPerm_inv π
        ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.ne_of_val_ne (by simp))))
    simp only [mul_inv_rev, inv_inv, map_mul, map_inv, ← MonoidHom.comp_apply, ofWelded_ofPerm,
      hbase_lt ⟨i.1, by omega⟩] at hconj
    have hchi_eq : WeldedBraidGroup.chi (π ⟨i.1, by omega⟩) (π ⟨i.1 + 1, by omega⟩)
        (π.injective.ne (Fin.ne_of_val_ne (by simp))) = WeldedBraidGroup.chi i j hij := by
      congr 1
    rw [hchi_eq] at hconj
    rw [map_inv, ← hconj, lambda, dite_eq_left hlt]
    have hdesc : rhoDesc n (i.1 + 1) (j.1 - 1 - i.1) (by omega) = u⁻¹ := rhoDesc_eq_inv_rhoAsc _
    dsimp only [π]
    rw [hdesc, map_inv, inv_inv, ← hu]
    dsimp only [u]; group
  · have hjlt : j.1 < i.1 := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    let u := rhoAsc n (j.1 + 1) (i.1 - 1 - j.1) (by omega)
    let π := (permHom n u)⁻¹
    have hu : u = ofPerm n (permHom n u) := rhoAsc_eq_ofPerm (by omega)
    have hπj : π j = j := by
      dsimp only [π]; rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      exact (permHom_rhoAsc_apply_outside (by omega) (Or.inl (by omega))).symm
    have hπj1 : π ⟨j.1 + 1, by omega⟩ = i := by
      dsimp only [π]; rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      have hi : i = ⟨j.1 + 1 + (i.1 - 1 - j.1), by have := i.2; omega⟩ :=
        Fin.ext (by simp; omega)
      exact ((congrArg (permHom n u) hi).trans
        (permHom_rhoAsc_apply_right (by omega) (by omega))).symm
    have hconj := congrArg (ofWelded n)
      (congrArg Inv.inv (WeldedBraidGroup.ofPerm_mul_chi_mul_ofPerm_inv π
        ⟨j.1 + 1, by omega⟩ ⟨j.1, by omega⟩ (Fin.ne_of_val_ne (by simp))))
    simp only [mul_inv_rev, inv_inv, map_mul, map_inv, ← MonoidHom.comp_apply, ofWelded_ofPerm,
      hbase_gt ⟨j.1, by omega⟩] at hconj
    have hchi_eq : WeldedBraidGroup.chi (π ⟨j.1 + 1, by omega⟩) (π ⟨j.1, by omega⟩)
        (π.injective.ne (Fin.ne_of_val_ne (by simp))) = WeldedBraidGroup.chi i j hij := by
      congr 1
    rw [hchi_eq] at hconj
    rw [map_inv, ← hconj, lambda, dite_eq_right hlt]
    have hdesc : rhoDesc n (j.1 + 1) (i.1 - 1 - j.1) (by omega) = u⁻¹ := rhoDesc_eq_inv_rhoAsc _
    dsimp only [π]
    rw [hdesc, map_inv, inv_inv, ← hu]
    dsimp only [u]; group

/-- Every pure generator `lambda i j hij` lies in `pureSubgroup n`. -/
theorem lambda_mem_pureSubgroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    lambda i j hij ∈ pureSubgroup n := by
  rw [← ofWelded_chi_inv_eq_lambda, mem_pureSubgroup_iff, ← MonoidHom.comp_apply,
    permHom_ofWelded, map_inv, WeldedBraidGroup.mem_pureSubgroup_iff.mp
      (WeldedBraidGroup.chi_mem_pureSubgroup i j hij), inv_one]

/-- Permutation conjugation law: $\iota(s)\,\lambda_{i,j}\,\iota(s)^{-1} = \lambda_{s(i), s(j)}$. -/
theorem ofPerm_mul_lambda_mul_ofPerm_inv {n : ℕ} (s : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i ≠ j) :
    ofPerm n s * lambda i j hij * (ofPerm n s)⁻¹ =
      lambda (s i) (s j) (s.injective.ne hij) := by
  rw [← ofWelded_chi_inv_eq_lambda, ← ofWelded_chi_inv_eq_lambda, ← ofWelded_ofPerm]
  have h := congrArg (ofWelded n)
    (congrArg Inv.inv (WeldedBraidGroup.ofPerm_mul_chi_mul_ofPerm_inv s i j hij))
  simp only [mul_inv_rev, inv_inv, map_mul, map_inv, MonoidHom.comp_apply] at h ⊢
  rw [← h]; group

/-- Word reversal exchanges `lambda i j hij` and `lambda j i hij.symm`. -/
theorem reverseOp_lambda {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    reverseOp n (lambda i j hij) = MulOpposite.op (lambda j i hij.symm) := by
  have hrev_adj : ∀ r : Fin (n - 1),
      reverseOp n (rho r * (sigma r)⁻¹) = MulOpposite.op ((sigma r)⁻¹ * rho r) := fun r ↦ by
    rw [map_mul, map_inv, reverseOp_rho, reverseOp_sigma, ← MulOpposite.op_inv,
      ← MulOpposite.op_mul]
  have hrev_adj' : ∀ r : Fin (n - 1),
      reverseOp n ((sigma r)⁻¹ * rho r) = MulOpposite.op (rho r * (sigma r)⁻¹) := fun r ↦ by
    rw [map_mul, map_inv, reverseOp_rho, reverseOp_sigma, ← MulOpposite.op_inv,
      ← MulOpposite.op_mul]
  have hrev_asc : ∀ (a k : ℕ) (hk : a + k ≤ n - 1),
      reverseOp n (rhoAsc n a k hk) = MulOpposite.op (rhoDesc n a k hk) := fun a k hk ↦ by
    rw [rhoDesc_eq_inv_rhoAsc, rhoAsc_eq_ofPerm hk, reverseOp_ofPerm, map_inv]
  have hrev_desc : ∀ (a k : ℕ) (hk : a + k ≤ n - 1),
      reverseOp n (rhoDesc n a k hk) = MulOpposite.op (rhoAsc n a k hk) := fun a k hk ↦ by
    rw [rhoDesc_eq_inv_rhoAsc, map_inv, rhoAsc_eq_ofPerm hk, reverseOp_ofPerm, ← MulOpposite.op_inv,
      ← map_inv, inv_inv]
  by_cases hlt : i < j
  · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
    rw [lambda, lambda]; simp only [hlt, hnot, ↓reduceDIte]
    rw [map_mul, map_mul, hrev_desc, hrev_adj, hrev_asc, ← MulOpposite.op_mul,
      ← MulOpposite.op_mul]
    congr 1; group
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
    rw [lambda, lambda]; simp only [hlt, hji, ↓reduceDIte]
    rw [map_mul, map_mul, hrev_desc, hrev_adj', hrev_asc, ← MulOpposite.op_mul,
      ← MulOpposite.op_mul]
    congr 1; group

private lemma exists_perm_pair_zero_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin n), π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b := by
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ a
  have h0 : π₁ ⟨0, by omega⟩ = a := Equiv.swap_apply_left _ _
  have hne : π₁.symm b ≠ ⟨0, by omega⟩ := fun h ↦
    hab (h0.symm.trans ((Equiv.symm_apply_eq π₁).mp h).symm)
  refine ⟨π₁ * Equiv.swap ⟨1, by omega⟩ (π₁.symm b), ?_, by simp⟩
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) hne.symm, h0]

private lemma exists_perm_triple {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∃ (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)),
      π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b ∧ π ⟨2, by omega⟩ = c := by
  have hn : 3 ≤ n := by
    simpa [hab, hac, hbc] using Finset.card_le_univ ({a, b, c} : Finset (Fin n))
  obtain ⟨π₁, h0, h1⟩ := exists_perm_pair_zero_one hab
  have hne0 : π₁.symm c ≠ ⟨0, by omega⟩ := fun h ↦
    hac (h0.symm.trans ((Equiv.symm_apply_eq π₁).mp h).symm)
  have hne1 : π₁.symm c ≠ ⟨1, by omega⟩ := fun h ↦
    hbc (h1.symm.trans ((Equiv.symm_apply_eq π₁).mp h).symm)
  refine ⟨hn, π₁ * Equiv.swap ⟨2, by omega⟩ (π₁.symm c), ?_, ?_, by simp⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) hne0.symm,
      h0]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) hne1.symm,
      h1]

private lemma commute_lambda_same_second {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    Commute (lambda i j hij) (lambda k j hkj) := by
  rw [← ofWelded_chi_inv_eq_lambda, ← ofWelded_chi_inv_eq_lambda]
  exact ((WeldedBraidGroup.commute_chi_same_tail hij hkj hik).inv_left.inv_right).map (ofWelded n)

private lemma commute_lambda_same_first {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Commute (lambda i j hij) (lambda i k hik) := by
  have h := (commute_lambda_same_second hij.symm hik.symm hjk).map (reverseOp n)
  rw [commute_iff_eq, reverseOp_lambda, reverseOp_lambda, ← MulOpposite.op_mul,
    ← MulOpposite.op_mul] at h
  exact (MulOpposite.op_injective h).symm

private lemma commute_lambda_chain_base {n : ℕ} (hn : 3 ≤ n) :
    Commute (lambda (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp)))
      (lambda (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ (Fin.ne_of_val_ne (by simp))) := by
  have hadj : ((⟨0, by omega⟩ : Fin (n - 1)) : ℕ) + 1 = (⟨1, by omega⟩ : Fin (n - 1)) := rfl
  rw [lambda_adjacent_lt (⟨0, by omega⟩ : Fin (n - 1)),
    lambda_adjacent_lt (⟨1, by omega⟩ : Fin (n - 1))]
  set s₀ := sigma (⟨0, by omega⟩ : Fin (n - 1))
  set s₁ := sigma (⟨1, by omega⟩ : Fin (n - 1))
  set r₀ := rho (⟨0, by omega⟩ : Fin (n - 1))
  set r₁ := rho (⟨1, by omega⟩ : Fin (n - 1))
  suffices hinv : (s₀ * r₀) * (s₁ * r₁) = (s₁ * r₁) * (s₀ * r₀) by
    have hi := congrArg Inv.inv hinv
    simp only [mul_inv_rev] at hi
    rw [show r₀⁻¹ = r₀ from rho_inv _, show r₁⁻¹ = r₁ from rho_inv _] at hi
    rw [commute_iff_eq]
    exact hi.symm
  have hmul : (s₀ * r₀ * (s₁ * r₁)) * (r₁ * s₀) = (s₁ * r₁ * (s₀ * r₀)) * (r₁ * s₀) := by
    have hL : (s₀ * r₀ * (s₁ * r₁)) * (r₁ * s₀) = s₀ * s₁ * s₀ * r₁ := by
      calc (s₀ * r₀ * (s₁ * r₁)) * (r₁ * s₀)
          = s₀ * r₀ * s₁ * (r₁ * r₁) * s₀ := by group
        _ = s₀ * (r₀ * s₁ * s₀) := by rw [rho_mul_self, mul_one]; group
        _ = s₀ * (s₁ * s₀ * r₁) := by rw [oc_rel hadj]
        _ = s₀ * s₁ * s₀ * r₁ := by group
    have hR : (s₁ * r₁ * (s₀ * r₀)) * (r₁ * s₀) = s₀ * s₁ * s₀ * r₁ := by
      calc (s₁ * r₁ * (s₀ * r₀)) * (r₁ * s₀)
          = s₁ * r₁ * s₀ * (r₀ * r₁ * s₀) := by group
        _ = s₁ * r₁ * s₀ * (s₁ * r₀ * r₁) := by rw [mixed_rel hadj]
        _ = s₁ * (r₁ * s₀ * s₁) * r₀ * r₁ := by group
        _ = s₁ * (s₀ * s₁ * r₀) * r₀ * r₁ := by rw [uc_rel hadj]
        _ = (s₁ * s₀ * s₁) * (r₀ * r₀) * r₁ := by group
        _ = s₀ * s₁ * s₀ * r₁ := by rw [sigma_braid (Or.inr hadj), rho_mul_self, mul_one]
    exact hL.trans hR.symm
  exact mul_right_cancel hmul

private lemma commute_lambda_chain {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Commute (lambda i j hij) (lambda j k hjk) := by
  obtain ⟨hn, π, h0, h1, h2⟩ := exists_perm_triple hij hik hjk
  have hconj := (commute_lambda_chain_base hn).map (MulAut.conj (ofPerm n π))
  simp only [MulAut.conj_apply, ofPerm_mul_lambda_mul_ofPerm_inv] at hconj
  have h1' : lambda (π ⟨0, by omega⟩) (π ⟨1, by omega⟩)
      (π.injective.ne (Fin.ne_of_val_ne (by simp))) = lambda i j hij := by
    congr 1
  have h2' : lambda (π ⟨1, by omega⟩) (π ⟨2, by omega⟩)
      (π.injective.ne (Fin.ne_of_val_ne (by simp))) = lambda j k hjk := by
    congr 1
  rwa [h1', h2'] at hconj

/-- Pairwise commutation in $UVP_n$: `lambda i j hij` and `lambda k l hkl` commute whenever
`{i, j} ≠ {k, l}` (equivalently, `(i, j) ≠ (k, l)` and `(i, j) ≠ (l, k)`). -/
theorem commute_lambda_of_ne {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hne1 : i ≠ k ∨ j ≠ l) (hne2 : i ≠ l ∨ j ≠ k) :
    Commute (lambda i j hij) (lambda k l hkl) := by
  by_cases hik : i = k
  · subst hik
    have hjl : j ≠ l := hne1.resolve_left (not_not.mpr rfl)
    exact commute_lambda_same_first hij hkl hjl
  · by_cases hjl : j = l
    · subst hjl
      exact commute_lambda_same_second hij hkl hik
    · by_cases hil : i = l
      · subst hil
        have hjk : j ≠ k := hne2.resolve_left (not_not.mpr rfl)
        exact (commute_lambda_chain hkl hij hjk.symm).symm
      · by_cases hjk : j = k
        · subst hjk
          exact commute_lambda_chain hij hkl hil
        · rw [← ofWelded_chi_inv_eq_lambda, ← ofWelded_chi_inv_eq_lambda]
          exact ((WeldedBraidGroup.commute_chi_of_disjoint hij hkl hik hil hjk hjl).inv_left
            |>.inv_right).map (ofWelded n)

end PureGenerators

end UnrestrictedVirtualBraidGroup

end Group

end PaperLib
