module

public import PaperLib.Combinatorics.SignedPermutation.CoxeterD
public import Mathlib.Data.ZMod.Defs
public import TauCeti.GroupTheory.Coxeter.Artin
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# The Type-$B_n$ Quotient of the Type-$B_n$ Artin Group

This module defines the quotient `TypeBQuotient n` of the type-$B_n$ Artin group
`TauCeti.ArtinGroup (TypeBQuotient.coxeterMatrixBRev n)` obtained by imposing the involution
relation $s_0^2 = 1$ on the boundary generator $s_0$ while retaining the Artin braid relations on
all generators $s_0, \sigma_0, \dots, \sigma_{n-2}$. Equivalently, `TypeBQuotient n` is presented by
generators $s_0$ ($0 < n$) and $\sigma_0, \dots, \sigma_{n-2}$ subject to $s_0^2 = 1$,
$s_0 \sigma_0 s_0 \sigma_0 = \sigma_0 s_0 \sigma_0 s_0$, $[s_0, \sigma_i] = 1$ for $i \ge 1$, and
the type-$A_{n-1}$ braid and commutation relations on $\sigma_i$.

## Main declarations

- `TypeBQuotient.coxeterMatrixBRev`, `TypeBQuotient.coxeterMatrixDRev`: reversed-index Coxeter
  matrices of types $B_n$ and $D_n$ on `Fin n` placing the special node at index `0`.
- `TypeBQuotient.relSet`, `TypeBQuotient.relNormal`, `TypeBQuotient`, `TypeBQuotient.mk`,
  `TypeBQuotient.s0`, `TypeBQuotient.sigma`: the defining normal closure of $\{s_0^2\}$, the
  quotient group `TypeBQuotient n`, the quotient homomorphism `mk n`, and the generators `s0` and
  `sigma`.
- `TypeBQuotient.s0_sq`, `TypeBQuotient.s0_mul_s0`, `TypeBQuotient.s0_inv`,
  `TypeBQuotient.s0_sigma_braid`, `TypeBQuotient.s0_comm_sigma`, `TypeBQuotient.sigma_braid`,
  `TypeBQuotient.sigma_comm`, `TypeBQuotient.lift`, `TypeBQuotient.liftFrom`,
  `TypeBQuotient.hom_ext`, `TypeBQuotient.closure_range`: defining relations, universal property,
  extensionality, and generation.
- `TypeBQuotient.ofTypeABraid`, `TypeBQuotient.ofTypeABraidToTypeD`,
  `TypeBQuotient.ofTypeDBraid`, `TypeBQuotient.ofTypeDBraid_comp_ofTypeABraidToTypeD`: canonical
  homomorphisms from the type-$A_{n-1}$ and type-$D_n$ Artin groups into `TypeBQuotient n` and
  triangle commutativity.
- `TypeBQuotient.toSignedPerm`, `TypeBQuotient.toSignedPerm_surjective`,
  `TypeBQuotient.toSignedPerm_comp_mk`, `TypeBQuotient.toSignedPerm_comp_ofTypeABraid`,
  `TypeBQuotient.toSignedPerm_comp_ofTypeDBraid`, `TypeBQuotient.strandIncl`: quotient projection
  onto `SignedPerm n` (restricting to `typeDSubgroup n` on the type-$D_n$ Artin group) and
  strand inclusion `TypeBQuotient (n + 1) →* TypeBQuotient (n + 2)`.
- `TypeBQuotient.s0_ne_one`, `TypeBQuotient.orderOf_s0`, `TypeBQuotient.sigma_ne_one`,
  `TypeBQuotient.subsingleton_zero`, `TypeBQuotient.rankOneEquiv`,
  `TypeBQuotient.s0_ne_one_two`, `TypeBQuotient.s0_ne_one_one`, `TypeBQuotient.orderOf_s0_one`,
  `TypeBQuotient.not_commute_s0_sigma_two`, `TypeBQuotient.ofTypeDBraid_three_nontrivial`:
  non-degeneracy, base-case structure, and small-rank witnesses.
-/

public section

namespace TypeBQuotient

/-- Reversed-index type-$B_n$ Coxeter matrix on `Fin n`, placing the double-bond node at `0` so
that `(0, 1)` carries entry `4` and consecutive pairs `(i + 1, i + 2)` carry entry `3`. -/
abbrev coxeterMatrixBRev (n : ℕ) : CoxeterMatrix (Fin n) :=
  (CoxeterMatrix.B n).reindex Fin.revPerm

/-- Reversed-index type-$D_n$ Coxeter matrix on `Fin n`, matching
`SignedPerm.typeDCoxeterSystemRev`: node `0` is the fork node joined to node `2`, while nodes
`1, …, n - 1` form a type-$A_{n-1}$ chain. -/
abbrev coxeterMatrixDRev (n : ℕ) : CoxeterMatrix (Fin n) :=
  ((TauCeti.DynkinType.D n).coxeterMatrix).reindex (SignedPerm.typeDRevEquiv n)

theorem coxeterMatrixBRev_def (n : ℕ) :
    coxeterMatrixBRev n = (CoxeterMatrix.B n).reindex Fin.revPerm := (rfl)

theorem coxeterMatrixDRev_def (n : ℕ) :
    coxeterMatrixDRev n =
      ((TauCeti.DynkinType.D n).coxeterMatrix).reindex (SignedPerm.typeDRevEquiv n) := (rfl)

/-- The defining relator set `{s_0^2}` (empty when `n = 0`) in the type-$B_n$ Artin group. -/
def relSet (n : ℕ) : Set (TauCeti.ArtinGroup (coxeterMatrixBRev n)) :=
  { x | ∃ h : 0 < n, x = (TauCeti.ArtinGroup.gen (coxeterMatrixBRev n) ⟨0, h⟩) ^ 2 }

theorem relSet_def (n : ℕ) :
    relSet n =
      { x | ∃ h : 0 < n, x = (TauCeti.ArtinGroup.gen (coxeterMatrixBRev n) ⟨0, h⟩) ^ 2 } :=
  (rfl)

@[simp, grind =]
theorem mem_relSet_iff {n : ℕ} {x : TauCeti.ArtinGroup (coxeterMatrixBRev n)} :
    x ∈ relSet n ↔ ∃ h : 0 < n, x = (TauCeti.ArtinGroup.gen (coxeterMatrixBRev n) ⟨0, h⟩) ^ 2 :=
  Iff.rfl

/-- The normal closure of `{s_0^2}` in `TauCeti.ArtinGroup (coxeterMatrixBRev n)`. -/
def relNormal (n : ℕ) : Subgroup (TauCeti.ArtinGroup (coxeterMatrixBRev n)) :=
  Subgroup.normalClosure (relSet n)

theorem relNormal_def (n : ℕ) :
    relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `TypeBQuotient.relNormal n`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := by
  rw [relNormal_def]
  exact Subgroup.normalClosure_normal

end TypeBQuotient

/-- The type-$B_n$ quotient group $B(B_n) / \langle\!\langle s_0^2 \rangle\!\rangle$ of the
type-$B_n$ Artin group obtained by making the boundary generator $s_0$ an involution. -/
abbrev TypeBQuotient (n : ℕ) : Type :=
  TauCeti.ArtinGroup (TypeBQuotient.coxeterMatrixBRev n) ⧸ TypeBQuotient.relNormal n

namespace TypeBQuotient

section Matrices

/-- Explicit formula for the entries of `coxeterMatrixBRev n`. -/
theorem coxeterMatrixBRev_apply {n : ℕ} (a b : Fin n) :
    coxeterMatrixBRev n a b =
      if a = b then 1
      else if (a.val = 0 ∧ b.val = 1) ∨ (b.val = 0 ∧ a.val = 1) then 4
      else if a.val + 1 = b.val ∨ b.val + 1 = a.val then 3
      else 2 := by
  rcases n with _ | m
  · exact a.elim0
  · simp only [coxeterMatrixBRev, CoxeterMatrix.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      CoxeterMatrix.B, Matrix.of_apply]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · have hrev_ne : a.rev ≠ b.rev := fun h ↦ hab (Fin.rev_injective h)
      have ha := a.isLt; have hb := b.isLt
      have hav : a.rev.val = m - a.val := by simp [Fin.val_rev]
      have hbv : b.rev.val = m - b.val := by simp [Fin.val_rev]
      have habv : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      rw [ite_eq_right hrev_ne, ite_eq_right hab]
      change (if (a.rev : ℕ) = m + 1 - 1 ∧ (b.rev : ℕ) = m + 1 - 2 ∨
          (b.rev : ℕ) = m + 1 - 1 ∧ (a.rev : ℕ) = m + 1 - 2 then 4
        else if (b.rev : ℕ) + 1 = (a.rev : ℕ) ∨ (a.rev : ℕ) + 1 = (b.rev : ℕ) then 3 else 2) = _
      rw [hav, hbv]; split_ifs <;> omega

/-- Explicit formula for the entries of `coxeterMatrixDRev n`. -/
theorem coxeterMatrixDRev_apply {n : ℕ} (a b : Fin n) :
    coxeterMatrixDRev n a b =
      if a = b then 1
      else if (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
          (1 ≤ a.val ∧ 1 ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) then 3
      else 2 := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [CoxeterMatrix.reindex_apply]
    have hrev_ne : (SignedPerm.typeDRevEquiv n).symm a ≠ (SignedPerm.typeDRevEquiv n).symm b :=
      fun h ↦ hab ((SignedPerm.typeDRevEquiv n).symm.injective h)
    rw [TauCeti.DynkinType.coxeterMatrix_D_apply n hrev_ne, ite_eq_right hab]
    let ia : Fin n := a.rev; let ib : Fin n := b.rev
    have hcartan : CartanMatrix.D n ((SignedPerm.typeDRevEquiv n).symm a)
        ((SignedPerm.typeDRevEquiv n).symm b) =
        if ia = ib then 2
        else if n ≤ 2 then 0
        else if ia.val + 1 = ib.val ∧ ib.val + 2 < n then -1
        else if ib.val + 1 = ia.val ∧ ia.val + 2 < n then -1
        else if ia.val + 3 = n ∧ (ib.val + 2 = n ∨ ib.val + 1 = n) then -1
        else if ib.val + 3 = n ∧ (ia.val + 2 = n ∨ ia.val + 1 = n) then -1
        else 0 := rfl
    have hia_ne : ia ≠ ib := fun h ↦ hab (Fin.rev_injective h)
    rw [hcartan, ite_eq_right hia_ne]
    clear hrev_ne hcartan hia_ne
    have ha := a.isLt; have hb := b.isLt
    have har : ia.val = n - (a.val + 1) := Fin.val_rev a
    have hbr : ib.val = n - (b.val + 1) := Fin.val_rev b
    have hab_val : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    suffices hiff : ((if n ≤ 2 then (0 : ℤ)
        else if ia.val + 1 = ib.val ∧ ib.val + 2 < n then -1
        else if ib.val + 1 = ia.val ∧ ia.val + 2 < n then -1
        else if ia.val + 3 = n ∧ (ib.val + 2 = n ∨ ib.val + 1 = n) then -1
        else if ib.val + 3 = n ∧ (ia.val + 2 = n ∨ ia.val + 1 = n) then -1
        else 0) = 0) ↔
        ¬ ((a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
          (1 ≤ a.val ∧ 1 ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val))) by
      by_cases hr : (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
          (1 ≤ a.val ∧ 1 ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val))
      · rw [ite_eq_left hr, ite_eq_right (fun hc ↦ hiff.mp hc hr)]
      · rw [ite_eq_right hr, ite_eq_left (hiff.mpr hr)]
    rw [har, hbr]; split_ifs <;> simp_all <;> omega

private lemma coxeterMatrixBRev_zero_one {n : ℕ} (hn : 2 ≤ n) :
    coxeterMatrixBRev n ⟨0, by omega⟩ ⟨1, by omega⟩ = 4 := by
  rw [coxeterMatrixBRev_apply]; split_ifs with h <;> simp_all [Fin.ext_iff]

private lemma coxeterMatrixBRev_zero_of_two_le {n : ℕ} {j : Fin n} (hj : 2 ≤ j.val) :
    coxeterMatrixBRev n ⟨0, by omega⟩ j = 2 := by
  rw [coxeterMatrixBRev_apply]; split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff]; all_goals omega

private lemma coxeterMatrixBRev_succ_succ_three {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    coxeterMatrixBRev n ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = 3 := by
  rw [coxeterMatrixBRev_apply]; split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff]

private lemma coxeterMatrixBRev_succ_succ_two {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    coxeterMatrixBRev n ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = 2 := by
  rw [coxeterMatrixBRev_apply]; split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff]; omega

private lemma coxeterMatrixDRev_zero_one {n : ℕ} (hn : 2 ≤ n) :
    coxeterMatrixDRev n ⟨0, by omega⟩ ⟨1, by omega⟩ = 2 := by
  rw [coxeterMatrixDRev_apply]; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]

private lemma coxeterMatrixDRev_zero_two {n : ℕ} (hn : 3 ≤ n) :
    coxeterMatrixDRev n ⟨0, by omega⟩ ⟨2, by omega⟩ = 3 := by
  rw [coxeterMatrixDRev_apply]; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]

private lemma coxeterMatrixDRev_zero_of_three_le {n : ℕ} {j : Fin n} (hj : 3 ≤ j.val) :
    coxeterMatrixDRev n ⟨0, by omega⟩ j = 2 := by
  rw [coxeterMatrixDRev_apply]; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]; all_goals omega

private lemma coxeterMatrixDRev_succ_succ_three {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    coxeterMatrixDRev n ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = 3 := by
  rw [coxeterMatrixDRev_apply]; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]

private lemma coxeterMatrixDRev_succ_succ_two {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    coxeterMatrixDRev n ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = 2 := by
  rw [coxeterMatrixDRev_apply]; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]; omega

end Matrices

section Presentation

/-- The canonical quotient homomorphism from the type-$B_n$ Artin group onto `TypeBQuotient n`. -/
def mk (n : ℕ) : TauCeti.ArtinGroup (coxeterMatrixBRev n) →* TypeBQuotient n :=
  QuotientGroup.mk' (relNormal n)

theorem mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) := (rfl)

/-- The quotient homomorphism `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- Induction principle on `TypeBQuotient n` along the quotient map `mk n`. -/
@[elab_as_elim]
theorem induction_on {n : ℕ} {p : TypeBQuotient n → Prop} (x : TypeBQuotient n)
    (h : ∀ g : TauCeti.ArtinGroup (coxeterMatrixBRev n), p (mk n g)) : p x :=
  (mk_surjective n x).elim fun g hg ↦ hg ▸ h g

/-- The boundary involution generator $s_0$ of `TypeBQuotient n` when `0 < n`. -/
def s0 {n : ℕ} (hn : 0 < n) : TypeBQuotient n :=
  mk n (TauCeti.ArtinGroup.gen (coxeterMatrixBRev n) ⟨0, hn⟩)

theorem s0_def {n : ℕ} (hn : 0 < n) :
    s0 hn = mk n (TauCeti.ArtinGroup.gen (coxeterMatrixBRev n) ⟨0, hn⟩) := (rfl)

/-- The elementary braid generator $\sigma_i$ ($i \in \{0, \dots, n - 2\}$) of
`TypeBQuotient n`. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : TypeBQuotient n :=
  mk n (TauCeti.ArtinGroup.gen (coxeterMatrixBRev n) ⟨i.val + 1, by omega⟩)

theorem sigma_def {n : ℕ} (i : Fin (n - 1)) :
    sigma i = mk n (TauCeti.ArtinGroup.gen (coxeterMatrixBRev n) ⟨i.val + 1, by omega⟩) := (rfl)

/-- Generator induction principle on `TypeBQuotient n` over `s0`, `sigma`, `1`, multiplication,
and inversion. -/
@[elab_as_elim]
theorem gen_induction_on {n : ℕ} {p : TypeBQuotient n → Prop} (x : TypeBQuotient n)
    (hs0 : ∀ hn : 0 < n, p (s0 hn)) (hsigma : ∀ i : Fin (n - 1), p (sigma i)) (one : p 1)
    (mul : ∀ a b : TypeBQuotient n, p a → p b → p (a * b))
    (inv : ∀ a : TypeBQuotient n, p a → p a⁻¹) : p x := by
  refine induction_on x fun g ↦ ?_
  induction g using TauCeti.ArtinGroup.gen_induction_on with
  | one => simpa only [map_one] using one
  | mul a b ha hb => simpa only [map_mul] using mul (mk n a) (mk n b) ha hb
  | inv a ha => simpa only [map_inv] using inv (mk n a) ha
  | gen i =>
    rcases i with ⟨_ | k, hk⟩
    · rw [← s0_def]; exact hs0 (by omega)
    · rw [← sigma_def ⟨k, by omega⟩]; exact hsigma ⟨k, by omega⟩

/-- The boundary generator `s0 hn` has square `1`. -/
@[simp, grind =]
theorem s0_sq {n : ℕ} (hn : 0 < n) : s0 hn ^ 2 = 1 := by
  rw [s0_def, ← map_pow, mk_def, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨hn, rfl⟩

/-- Self-multiplication relation `s0 hn * s0 hn = 1`. -/
@[simp, grind =]
theorem s0_mul_s0 {n : ℕ} (hn : 0 < n) : s0 hn * s0 hn = 1 := by rw [← pow_two, s0_sq hn]

/-- The boundary generator `s0 hn` is its own inverse. -/
@[simp, grind =]
theorem s0_inv {n : ℕ} (hn : 0 < n) : (s0 hn)⁻¹ = s0 hn := inv_eq_iff_mul_eq_one.mpr (s0_mul_s0 hn)

@[simp, grind =]
lemma mul_s0_mul_self {n : ℕ} (x : TypeBQuotient n) (hn : 0 < n) : x * s0 hn * s0 hn = x := by
  rw [mul_assoc, s0_mul_s0 hn, mul_one]

/-- Length-four type-$B$ braid relation between `s0` and `sigma ⟨0, _⟩` when `2 ≤ n`. -/
theorem s0_sigma_braid {n : ℕ} (hn : 2 ≤ n) :
    s0 (n := n) (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega) * sigma ⟨0, by omega⟩ =
      sigma ⟨0, by omega⟩ * s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega) := by
  have hb := TauCeti.ArtinGroup.prod_map_gen_braidWord (coxeterMatrixBRev n)
    ⟨0, by omega⟩ ⟨1, by omega⟩
  have h01 : coxeterMatrixBRev n ⟨0, by omega⟩ ⟨1, by omega⟩ = 4 := coxeterMatrixBRev_zero_one hn
  have h10 : coxeterMatrixBRev n ⟨1, by omega⟩ ⟨0, by omega⟩ = 4 := by
    rw [CoxeterMatrix.symmetric]; exact h01
  rw [CoxeterSystem.braidWord, h01, CoxeterSystem.braidWord, h10,
    TauCeti.prod_map_alternatingWord, TauCeti.prod_map_alternatingWord] at hb
  simp only [show Even 4 by decide, ↓reduceIte, one_mul, show 4 / 2 = 2 by decide, pow_two] at hb
  have hmk := congrArg (mk n) hb
  simp only [map_mul, ← mul_assoc] at hmk
  rw [s0_def, sigma_def]
  simpa only [← mul_assoc] using hmk

/-- The boundary generator `s0` commutes with `sigma i` whenever `1 ≤ (i : ℕ)`. -/
theorem s0_comm_sigma {n : ℕ} {i : Fin (n - 1)} (hi : 1 ≤ (i : ℕ)) :
    s0 (n := n) (by omega) * sigma i = sigma i * s0 (by omega) := by
  have h := congrArg (mk n) (TauCeti.ArtinGroup.gen_mul_gen_comm (coxeterMatrixBRev n)
    (coxeterMatrixBRev_zero_of_two_le (n := n) (j := ⟨i.val + 1, by omega⟩) (by dsimp; omega)))
  rw [s0_def, sigma_def]; simpa only [map_mul] using h

/-- Type-$A$ braid relation between adjacent generators `sigma i` and `sigma j`. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  have h := congrArg (mk n) (TauCeti.ArtinGroup.gen_braid (coxeterMatrixBRev n)
    (coxeterMatrixBRev_succ_succ_three h))
  rw [sigma_def, sigma_def]; simpa only [map_mul] using h

/-- Distant generators `sigma i` and `sigma j` (`|i - j| ≥ 2`) commute. -/
theorem sigma_comm {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sigma i * sigma j = sigma j * sigma i := by
  have h := congrArg (mk n) (TauCeti.ArtinGroup.gen_mul_gen_comm (coxeterMatrixBRev n)
    (coxeterMatrixBRev_succ_succ_two h))
  rw [sigma_def, sigma_def]; simpa only [map_mul] using h

/-- Universal property of `TypeBQuotient n` from the type-$B_n$ Artin presentation plus
`f 0 ^ 2 = 1`. -/
def lift {n : ℕ} {G : Type*} [Group G] (f : Fin n → G)
    (hf0 : ∀ h : 0 < n, f ⟨0, h⟩ ^ 2 = 1)
    (hbraid : ∀ i i', ((CoxeterSystem.braidWord (coxeterMatrixBRev n) i i').map f).prod =
      ((CoxeterSystem.braidWord (coxeterMatrixBRev n) i' i).map f).prod) :
    TypeBQuotient n →* G :=
  QuotientGroup.lift (relNormal n) (TauCeti.ArtinGroup.lift (coxeterMatrixBRev n) f hbraid) <| by
    rw [relNormal_def]
    refine Subgroup.normalClosure_le_normal ?_
    rintro x ⟨h, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, TauCeti.ArtinGroup.lift_gen]
    exact hf0 h

@[simp]
theorem lift_mk {n : ℕ} {G : Type*} [Group G] (f : Fin n → G)
    (hf0 : ∀ h : 0 < n, f ⟨0, h⟩ ^ 2 = 1)
    (hbraid : ∀ i i', ((CoxeterSystem.braidWord (coxeterMatrixBRev n) i i').map f).prod =
      ((CoxeterSystem.braidWord (coxeterMatrixBRev n) i' i).map f).prod)
    (x : TauCeti.ArtinGroup (coxeterMatrixBRev n)) :
    lift f hf0 hbraid (mk n x) = TauCeti.ArtinGroup.lift (coxeterMatrixBRev n) f hbraid x :=
  (rfl)

/-- Value of `TypeBQuotient.lift` on `s0 hn`. -/
@[simp, grind =]
theorem lift_s0 {n : ℕ} {G : Type*} [Group G] (f : Fin n → G)
    (hf0 : ∀ h : 0 < n, f ⟨0, h⟩ ^ 2 = 1)
    (hbraid : ∀ i i', ((CoxeterSystem.braidWord (coxeterMatrixBRev n) i i').map f).prod =
      ((CoxeterSystem.braidWord (coxeterMatrixBRev n) i' i).map f).prod)
    (hn : 0 < n) : lift f hf0 hbraid (s0 hn) = f ⟨0, hn⟩ := by
  rw [s0_def, lift_mk, TauCeti.ArtinGroup.lift_gen]

/-- Value of `TypeBQuotient.lift` on `sigma i`. -/
@[simp, grind =]
theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (f : Fin n → G)
    (hf0 : ∀ h : 0 < n, f ⟨0, h⟩ ^ 2 = 1)
    (hbraid : ∀ i i', ((CoxeterSystem.braidWord (coxeterMatrixBRev n) i i').map f).prod =
      ((CoxeterSystem.braidWord (coxeterMatrixBRev n) i' i).map f).prod)
    (i : Fin (n - 1)) : lift f hf0 hbraid (sigma i) = f ⟨i.val + 1, by omega⟩ := by
  rw [sigma_def, lift_mk, TauCeti.ArtinGroup.lift_gen]

private lemma braidWord_eq_of_lt {B G : Type*} [LinearOrder B] [Group G]
    (M : CoxeterMatrix B) (f : B → G)
    (h : ∀ {a b : B}, a < b →
      ((CoxeterSystem.braidWord M a b).map f).prod =
        ((CoxeterSystem.braidWord M b a).map f).prod) (a b : B) :
    ((CoxeterSystem.braidWord M a b).map f).prod =
      ((CoxeterSystem.braidWord M b a).map f).prod := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact h hab
  · rfl
  · exact (h hba).symm

private lemma braidWord_four_eq {B G : Type*} [Group G] {M : CoxeterMatrix B} (f : B → G)
    {a b : B} (hab : M a b = 4) (hrel : f a * f b * f a * f b = f b * f a * f b * f a) :
    ((CoxeterSystem.braidWord M a b).map f).prod =
      ((CoxeterSystem.braidWord M b a).map f).prod := by
  have hba : M b a = 4 := by rw [M.symmetric]; exact hab
  rw [CoxeterSystem.braidWord, hab, CoxeterSystem.braidWord, hba,
    TauCeti.prod_map_alternatingWord, TauCeti.prod_map_alternatingWord]
  simp only [show Even 4 by decide, ↓reduceIte, one_mul, show 4 / 2 = 2 by decide, pow_two]
  simpa only [← mul_assoc] using hrel

private lemma braidWord_three_eq {B G : Type*} [Group G] {M : CoxeterMatrix B} (f : B → G)
    {a b : B} (hab : M a b = 3) (hrel : f a * f b * f a = f b * f a * f b) :
    ((CoxeterSystem.braidWord M a b).map f).prod =
      ((CoxeterSystem.braidWord M b a).map f).prod := by
  have hba : M b a = 3 := by rw [M.symmetric]; exact hab
  rw [CoxeterSystem.braidWord, hab, CoxeterSystem.braidWord, hba,
    TauCeti.prod_map_alternatingWord_three, TauCeti.prod_map_alternatingWord_three]
  exact hrel.symm

private lemma braidWord_two_eq {B G : Type*} [Group G] {M : CoxeterMatrix B} (f : B → G)
    {a b : B} (hab : M a b = 2) (hrel : f a * f b = f b * f a) :
    ((CoxeterSystem.braidWord M a b).map f).prod =
      ((CoxeterSystem.braidWord M b a).map f).prod := by
  have hba : M b a = 2 := by rw [M.symmetric]; exact hab
  rw [CoxeterSystem.braidWord, hab, CoxeterSystem.braidWord, hba,
    TauCeti.prod_map_alternatingWord_two, TauCeti.prod_map_alternatingWord_two]
  exact hrel

/-- Direct generator-level universal property of `TypeBQuotient n` from elements `a0` and
`as : Fin (n - 1) → G` satisfying the defining relations. -/
def liftFrom {n : ℕ} {G : Type*} [Group G] (a0 : 0 < n → G) (as : Fin (n - 1) → G)
    (ha0 : ∀ h : 0 < n, a0 h ^ 2 = 1)
    (ha0s0 : ∀ h : 2 ≤ n,
      a0 (by omega) * as ⟨0, by omega⟩ * a0 (by omega) * as ⟨0, by omega⟩ =
        as ⟨0, by omega⟩ * a0 (by omega) * as ⟨0, by omega⟩ * a0 (by omega))
    (ha0comm : ∀ (h : 0 < n) {i : Fin (n - 1)}, 1 ≤ (i : ℕ) → a0 h * as i = as i * a0 h)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      as i * as j * as i = as j * as i * as j)
    (hcomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      as i * as j = as j * as i) : TypeBQuotient n →* G :=
  let f : Fin n → G := fun k ↦
    if hk : k.val = 0 then a0 (by omega) else as ⟨k.val - 1, by omega⟩
  lift f (fun h ↦ by simp only [f, ↓reduceDIte]; exact ha0 h) <|
    braidWord_eq_of_lt (coxeterMatrixBRev n) f fun {a b} hab ↦ by
      rcases a with ⟨_ | ia, ha⟩ <;> rcases b with ⟨_ | jb, hb⟩
      · rfl
      · rcases jb with _ | jb'
        · refine braidWord_four_eq f (coxeterMatrixBRev_zero_one (by omega)) ?_
          simp only [f, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self]
          exact ha0s0 (by omega)
        · refine braidWord_two_eq f
              (coxeterMatrixBRev_zero_of_two_le (j := ⟨jb' + 2, hb⟩) (by dsimp; omega)) ?_
          simp only [f, ↓reduceDIte, show jb' + 2 ≠ 0 by omega, Nat.add_sub_cancel]
          exact ha0comm (by omega) (by dsimp; omega)
      · rw [Fin.lt_def] at hab; dsimp at hab; omega
      · have hij : ia < jb := Nat.lt_of_succ_lt_succ (Fin.lt_def.mp hab)
        let i : Fin (n - 1) := ⟨ia, by omega⟩
        let j : Fin (n - 1) := ⟨jb, by omega⟩
        by_cases hadj : (i : ℕ) + 1 = j
        · refine braidWord_three_eq f (coxeterMatrixBRev_succ_succ_three (Or.inl hadj)) ?_
          simp only [f, show ia + 1 ≠ 0 by omega, show jb + 1 ≠ 0 by omega, ↓reduceDIte,
            Nat.add_sub_cancel]
          exact hbraid (Or.inl hadj)
        · have h2 : (i : ℕ) + 2 ≤ j := by dsimp [i, j] at *; omega
          refine braidWord_two_eq f (coxeterMatrixBRev_succ_succ_two (Or.inl h2)) ?_
          simp only [f, show ia + 1 ≠ 0 by omega, show jb + 1 ≠ 0 by omega, ↓reduceDIte,
            Nat.add_sub_cancel]
          exact hcomm (Or.inl h2)

/-- Value of `TypeBQuotient.liftFrom` on `s0 hn`. -/
@[simp, grind =]
theorem liftFrom_s0 {n : ℕ} {G : Type*} [Group G] (a0 : 0 < n → G) (as : Fin (n - 1) → G)
    (ha0) (ha0s0) (ha0comm) (hbraid) (hcomm) (hn : 0 < n) :
    liftFrom a0 as ha0 ha0s0 ha0comm hbraid hcomm (s0 hn) = a0 hn := by
  simp [liftFrom]

/-- Value of `TypeBQuotient.liftFrom` on `sigma i`. -/
@[simp, grind =]
theorem liftFrom_sigma {n : ℕ} {G : Type*} [Group G] (a0 : 0 < n → G) (as : Fin (n - 1) → G)
    (ha0) (ha0s0) (ha0comm) (hbraid) (hcomm) (i : Fin (n - 1)) :
    liftFrom a0 as ha0 ha0s0 ha0comm hbraid hcomm (sigma i) = as i := by
  simp [liftFrom]

/-- Two homomorphisms out of `TypeBQuotient n` agree if and only if they agree on `s0` and every
`sigma i`. -/
@[ext high]
theorem hom_ext {n : ℕ} {G : Type*} [Group G] {f g : TypeBQuotient n →* G}
    (h0 : ∀ hn : 0 < n, f (s0 hn) = g (s0 hn))
    (hs : ∀ i : Fin (n - 1), f (sigma i) = g (sigma i)) : f = g := by
  refine MonoidHom.ext fun x ↦ ?_
  induction x using gen_induction_on with
  | hs0 hn => exact h0 hn
  | hsigma i => exact hs i
  | one => simp
  | mul a b ha hb => simp [ha, hb]
  | inv a ha => simp [ha]

/-- Extensionality on `TypeBQuotient n` along the quotient map `mk n`. -/
theorem hom_ext_mk {n : ℕ} {G : Type*} [Group G] {f g : TypeBQuotient n →* G}
    (h : ∀ x : TauCeti.ArtinGroup (coxeterMatrixBRev n), f (mk n x) = g (mk n x)) : f = g := by
  ext x <;> exact h _

/-- The generators `s0` and `sigma i` generate `TypeBQuotient n`. -/
@[simp]
theorem closure_range (n : ℕ) :
    Subgroup.closure (Set.range (s0 (n := n)) ∪ Set.range (sigma (n := n))) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  induction x using gen_induction_on with
  | hs0 hn => exact Subgroup.subset_closure (Or.inl ⟨hn, rfl⟩)
  | hsigma i => exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
  | one => exact Subgroup.one_mem _
  | mul _ _ ha hb => exact Subgroup.mul_mem _ ha hb
  | inv _ ha => exact Subgroup.inv_mem _ ha

/-- The images under `mk n` of the standard Artin generators generate `TypeBQuotient n`. -/
@[simp]
theorem closure_range_mk_gen (n : ℕ) :
    Subgroup.closure (Set.range fun i : Fin n ↦
      mk n (TauCeti.ArtinGroup.gen (coxeterMatrixBRev n) i)) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  obtain ⟨g, rfl⟩ := mk_surjective n x
  induction g using TauCeti.ArtinGroup.gen_induction_on with
  | gen i => exact Subgroup.subset_closure ⟨i, rfl⟩
  | one => simpa only [map_one] using Subgroup.one_mem _
  | mul _ _ ha hb => simpa only [map_mul] using Subgroup.mul_mem _ ha hb
  | inv _ ha => simpa only [map_inv] using Subgroup.inv_mem _ ha

end Presentation

section Homomorphisms

/-- Canonical homomorphism from the classical braid group `TauCeti.BraidGroup n` into
`TypeBQuotient n`, mapping `TauCeti.BraidGroup.sigma i` to `TypeBQuotient.sigma i`. -/
def ofTypeABraid (n : ℕ) : TauCeti.BraidGroup n →* TypeBQuotient n :=
  TauCeti.BraidGroup.lift (sigma (n := n)) sigma_comm sigma_braid

/-- Action of `ofTypeABraid n` on an elementary braid `TauCeti.BraidGroup.sigma i`. -/
@[simp, grind =]
theorem ofTypeABraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofTypeABraid n (TauCeti.BraidGroup.sigma i) = sigma i := by
  rw [ofTypeABraid, TauCeti.BraidGroup.lift_sigma]

/-- Canonical homomorphism from the classical braid group `TauCeti.BraidGroup n` into the
type-$D_n$ Artin group `TauCeti.ArtinGroup (coxeterMatrixDRev n)`, sending `sigma i` to the chain
generator at index `i + 1`. -/
def ofTypeABraidToTypeD (n : ℕ) :
    TauCeti.BraidGroup n →* TauCeti.ArtinGroup (coxeterMatrixDRev n) :=
  TauCeti.BraidGroup.lift
    (fun i : Fin (n - 1) ↦ TauCeti.ArtinGroup.gen (coxeterMatrixDRev n) ⟨i.val + 1, by omega⟩)
    (fun {i j} h ↦ TauCeti.ArtinGroup.gen_mul_gen_comm _ (coxeterMatrixDRev_succ_succ_two h))
    (fun {i j} h ↦ TauCeti.ArtinGroup.gen_braid _ (coxeterMatrixDRev_succ_succ_three h))

/-- Action of `ofTypeABraidToTypeD n` on `TauCeti.BraidGroup.sigma i`. -/
@[simp, grind =]
theorem ofTypeABraidToTypeD_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofTypeABraidToTypeD n (TauCeti.BraidGroup.sigma i) =
      TauCeti.ArtinGroup.gen (coxeterMatrixDRev n) ⟨i.val + 1, by omega⟩ := by
  rw [ofTypeABraidToTypeD, TauCeti.BraidGroup.lift_sigma]

/-- Canonical homomorphism from the type-$D_n$ Artin group (`2 ≤ n`) into `TypeBQuotient n`,
mapping the fork generator `gen 0` to `s0 * sigma 0 * s0` and `gen (k + 1)` to `sigma k`. -/
def ofTypeDBraid {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.ArtinGroup (coxeterMatrixDRev n) →* TypeBQuotient n :=
  let g : Fin n → TypeBQuotient n := fun i ↦
    if i.val = 0 then s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)
    else sigma ⟨i.val - 1, by omega⟩
  TauCeti.ArtinGroup.lift (coxeterMatrixDRev n) g <|
    braidWord_eq_of_lt (coxeterMatrixDRev n) g fun {a b} hab ↦ by
      have h01 : (s0 (n := n) (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) *
          sigma ⟨0, by omega⟩ =
          sigma ⟨0, by omega⟩ * (s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) := by
        simpa only [mul_assoc] using s0_sigma_braid hn
      have h02 : ∀ hn3 : 3 ≤ n,
          (s0 (n := n) (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) * sigma ⟨1, by omega⟩ *
              (s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) =
            sigma ⟨1, by omega⟩ * (s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) *
              sigma ⟨1, by omega⟩ := by
        intro hn3
        have hc1 : s0 (n := n) (by omega) * sigma ⟨1, by omega⟩ =
            sigma ⟨1, by omega⟩ * s0 (by omega) :=
          s0_comm_sigma (i := ⟨1, by omega⟩) (by dsimp; omega)
        have hss : s0 (n := n) (by omega) *
            (s0 (by omega) * (sigma ⟨0, by omega⟩ * s0 (by omega))) =
            sigma ⟨0, by omega⟩ * s0 (by omega) := by rw [← mul_assoc, s0_mul_s0, one_mul]
        calc (s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) * sigma ⟨1, by omega⟩ *
              (s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega))
            = s0 (by omega) * (sigma ⟨0, by omega⟩ * ((s0 (by omega) * sigma ⟨1, by omega⟩) *
                (s0 (by omega) * (sigma ⟨0, by omega⟩ * s0 (by omega))))) := by
                  simp only [mul_assoc]
          _ = s0 (by omega) * (sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩) *
                s0 (by omega) := by rw [hc1]; simp only [mul_assoc, hss]
          _ = (s0 (by omega) * sigma ⟨1, by omega⟩) * (sigma ⟨0, by omega⟩ *
                (sigma ⟨1, by omega⟩ * s0 (by omega))) := by
                  rw [sigma_braid (Or.inl rfl)]; simp only [mul_assoc]
          _ = sigma ⟨1, by omega⟩ * (s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) *
                sigma ⟨1, by omega⟩ := by
                  rw [hc1]; conv_lhs => rhs; rhs; rw [← hc1]
                  simp only [mul_assoc]
      have h0ge : ∀ {k : Fin (n - 1)}, 2 ≤ k.val →
          (s0 (n := n) (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) * sigma k =
            sigma k * (s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) := by
        intro k hk
        have hc1 : s0 (n := n) (by omega) * sigma k = sigma k * s0 (by omega) :=
          s0_comm_sigma (by omega)
        have hc2 : sigma (n := n) ⟨0, by omega⟩ * sigma k = sigma k * sigma ⟨0, by omega⟩ :=
          sigma_comm (Or.inl (by dsimp; omega))
        calc (s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) * sigma k
            = s0 (by omega) * (sigma ⟨0, by omega⟩ * sigma k) * s0 (by omega) := by
                simp only [mul_assoc, hc1]
          _ = sigma k * (s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega)) := by
                rw [hc2]; simp only [← mul_assoc, hc1]
      rcases a with ⟨_ | ia, ha⟩ <;> rcases b with ⟨_ | jb, hb⟩
      · rfl
      · rcases jb with _ | _ | jb'
        · refine braidWord_two_eq g (coxeterMatrixDRev_zero_one hn) ?_
          simpa only [g, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self] using h01
        · refine braidWord_three_eq g (coxeterMatrixDRev_zero_two (by omega)) ?_
          simpa only [g, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega] using h02 (by omega)
        · refine braidWord_two_eq g
              (coxeterMatrixDRev_zero_of_three_le (j := ⟨jb' + 3, hb⟩) (by dsimp; omega)) ?_
          simpa only [g, ↓reduceIte, show jb' + 3 ≠ 0 by omega, Nat.add_sub_cancel] using
            h0ge (k := ⟨jb' + 2, by omega⟩) (by dsimp; omega)
      · rw [Fin.lt_def] at hab; dsimp at hab; omega
      · have hij : ia < jb := Nat.lt_of_succ_lt_succ (Fin.lt_def.mp hab)
        let i : Fin (n - 1) := ⟨ia, by omega⟩
        let j : Fin (n - 1) := ⟨jb, by omega⟩
        by_cases hadj : (i : ℕ) + 1 = j
        · refine braidWord_three_eq g (coxeterMatrixDRev_succ_succ_three (Or.inl hadj)) ?_
          simp only [g, show ia + 1 ≠ 0 by omega, show jb + 1 ≠ 0 by omega, ↓reduceIte,
            Nat.add_sub_cancel]; exact sigma_braid (Or.inl hadj)
        · have h2 : (i : ℕ) + 2 ≤ j := by dsimp [i, j] at *; omega
          refine braidWord_two_eq g (coxeterMatrixDRev_succ_succ_two (Or.inl h2)) ?_
          simp only [g, show ia + 1 ≠ 0 by omega, show jb + 1 ≠ 0 by omega, ↓reduceIte,
            Nat.add_sub_cancel]; exact sigma_comm (Or.inl h2)

/-- Action of `ofTypeDBraid hn` on the fork generator `gen ⟨0, _⟩`. -/
@[simp, grind =]
theorem ofTypeDBraid_gen_zero {n : ℕ} (hn : 2 ≤ n) :
    ofTypeDBraid hn (TauCeti.ArtinGroup.gen (coxeterMatrixDRev n) ⟨0, by omega⟩) =
      s0 (by omega) * sigma ⟨0, by omega⟩ * s0 (by omega) := by simp [ofTypeDBraid]

/-- Action of `ofTypeDBraid hn` on the chain generator `gen ⟨i + 1, _⟩`. -/
@[simp, grind =]
theorem ofTypeDBraid_gen_succ {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    ofTypeDBraid hn (TauCeti.ArtinGroup.gen (coxeterMatrixDRev n) ⟨i.val + 1, by omega⟩) =
      sigma i := by simp [ofTypeDBraid]

/-- Triangle commutativity: factoring `ofTypeABraid n : BraidGroup n →* TypeBQuotient n` through
the type-$D_n$ Artin group via `ofTypeABraidToTypeD n` and `ofTypeDBraid hn`. -/
theorem ofTypeDBraid_comp_ofTypeABraidToTypeD {n : ℕ} (hn : 2 ≤ n) :
    (ofTypeDBraid hn).comp (ofTypeABraidToTypeD n) = ofTypeABraid n := by
  apply TauCeti.BraidGroup.hom_ext; intro i; simp

/-- Canonical quotient homomorphism from `TypeBQuotient n` onto the hyperoctahedral group
`SignedPerm n`, descending `TauCeti.ArtinGroup.toCoxeterGroup (SignedPerm.coxeterSystemRev n)`. -/
noncomputable def toSignedPerm (n : ℕ) : TypeBQuotient n →* SignedPerm n :=
  QuotientGroup.lift (relNormal n)
    (TauCeti.ArtinGroup.toCoxeterGroup (SignedPerm.coxeterSystemRev n)) <| by
      rw [relNormal_def]
      refine Subgroup.normalClosure_le_normal ?_
      rintro x ⟨h, rfl⟩
      rcases n with _ | m
      · omega
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, TauCeti.ArtinGroup.toCoxeterGroup_gen,
          SignedPerm.coxeterSystemRev_simple, show (⟨0, h⟩ : Fin (m + 1)) = 0 from rfl,
          SignedPerm.coxeterSimpleRev_zero, pow_two, SignedPerm.flipGen_mul_self]

/-- Action of `toSignedPerm n` on the quotient map `mk n`. -/
theorem toSignedPerm_comp_mk (n : ℕ) :
    (toSignedPerm n).comp (mk n) =
      TauCeti.ArtinGroup.toCoxeterGroup (SignedPerm.coxeterSystemRev n) := (rfl)

/-- Action of `toSignedPerm n` on the boundary generator `s0 hn`. -/
@[simp, grind =]
theorem toSignedPerm_s0 {n : ℕ} (hn : 0 < n) :
    toSignedPerm n (s0 hn) = SignedPerm.flipGen ⟨0, hn⟩ := by
  rcases n with _ | m
  · omega
  · rw [s0_def, ← MonoidHom.comp_apply, toSignedPerm_comp_mk,
      TauCeti.ArtinGroup.toCoxeterGroup_gen, SignedPerm.coxeterSystemRev_simple]; rfl

/-- Action of `toSignedPerm n` on the braid generator `sigma i`. -/
@[simp, grind =]
theorem toSignedPerm_sigma {n : ℕ} (i : Fin (n - 1)) :
    toSignedPerm n (sigma i) = SignedPerm.swapGen i := by
  rcases n with _ | m
  · exact i.elim0
  · rw [sigma_def, ← MonoidHom.comp_apply, toSignedPerm_comp_mk,
      TauCeti.ArtinGroup.toCoxeterGroup_gen, SignedPerm.coxeterSystemRev_simple]; rfl

/-- The quotient homomorphism `toSignedPerm n : TypeBQuotient n →* SignedPerm n` is surjective. -/
theorem toSignedPerm_surjective (n : ℕ) : Function.Surjective (toSignedPerm n) := by
  intro w
  obtain ⟨g, rfl⟩ := TauCeti.ArtinGroup.toCoxeterGroup_surjective (SignedPerm.coxeterSystemRev n) w
  exact ⟨mk n g, rfl⟩

/-- Compatibility of `toSignedPerm n` and `ofTypeABraid n` with `TauCeti.BraidGroup.permHom n`
embedded into `SignedPerm n`. -/
theorem toSignedPerm_comp_ofTypeABraid (n : ℕ) :
    (toSignedPerm n).comp (ofTypeABraid n) =
      (SignedPerm.permEmbedHom n).comp (TauCeti.BraidGroup.permHom n) := by
  apply TauCeti.BraidGroup.hom_ext; intro i
  simp only [MonoidHom.comp_apply, ofTypeABraid_sigma, toSignedPerm_sigma,
    TauCeti.BraidGroup.permHom_sigma]
  refine SignedPerm.ext ?_ (funext fun k ↦ rfl)
  simp only [SignedPerm.swapGen_perm, SignedPerm.permEmbedHom_perm,
    TauCeti.BraidGroup.transposition_eq_swap]
  rw [show TauCeti.BraidGroup.strand i = ⟨i.val, by omega⟩ from
      Fin.ext (TauCeti.BraidGroup.val_strand i),
    show TauCeti.BraidGroup.strandSucc i = ⟨i.val + 1, by omega⟩ from
      Fin.ext (TauCeti.BraidGroup.val_strandSucc i)]

private lemma flipGen_zero_mul_swapGen_zero_mul_flipGen_zero {n : ℕ} (hn : 2 ≤ n) :
    SignedPerm.flipGen ⟨0, by omega⟩ * SignedPerm.swapGen (n := n) ⟨0, by omega⟩ *
      SignedPerm.flipGen ⟨0, by omega⟩ = SignedPerm.forkGen hn := by
  refine SignedPerm.eq_of_forall_signedVal fun k ↦ ?_
  rw [SignedPerm.signedVal_forkGen, SignedPerm.signedVal_mul_flipGen,
    SignedPerm.signedVal_mul_swapGen]
  have hs0 : (SignedPerm.swapGen (n := n) ⟨0, by omega⟩).perm =
      Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ := rfl
  have hp0 : (SignedPerm.swapGen (n := n) ⟨0, by omega⟩).perm ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    rw [hs0]; simp
  have hp1 : (SignedPerm.swapGen (n := n) ⟨0, by omega⟩).perm ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    rw [hs0]; simp
  by_cases hk0 : k.val = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, ite_eq_left rfl, hp0,
      SignedPerm.signedVal_flipGen]; simp [Fin.ext_iff]
  · by_cases hk1 : k.val = 1
    · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1, ite_eq_right (by simp [Fin.ext_iff]), hp1,
        SignedPerm.signedVal_flipGen]; simp
    · have hne : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h)
      have hpk : (SignedPerm.swapGen (n := n) ⟨0, by omega⟩).perm k = k := by
        ext; rw [SignedPerm.val_swapGen_perm]; simp [hk0, hk1]
      rw [ite_eq_right hne, hpk, SignedPerm.signedVal_flipGen, ite_eq_right hne]; simp [hk0, hk1]

/-- Compatibility of `toSignedPerm n` and `ofTypeDBraid hn` with the type-$D_n$ Coxeter
projection onto `SignedPerm.typeDSubgroup n`. -/
theorem toSignedPerm_comp_ofTypeDBraid {n : ℕ} (hn : 2 ≤ n) :
    (toSignedPerm n).comp (ofTypeDBraid hn) =
      (SignedPerm.typeDSubgroup n).subtype.comp
        (TauCeti.ArtinGroup.toCoxeterGroup (SignedPerm.typeDCoxeterSystemRev hn)) := by
  apply TauCeti.ArtinGroup.hom_ext; intro i
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype,
    TauCeti.ArtinGroup.toCoxeterGroup_gen, SignedPerm.typeDCoxeterSystemRev_simple]
  by_cases hi0 : i.val = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, ofTypeDBraid_gen_zero hn, map_mul, map_mul,
      toSignedPerm_s0, toSignedPerm_sigma, SignedPerm.coe_typeDSimpleRev_zero]
    exact flipGen_zero_mul_swapGen_zero_mul_flipGen_zero hn
  · let k : Fin (n - 1) := ⟨i.val - 1, by omega⟩
    have hi : i = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [hi, ofTypeDBraid_gen_succ hn k, toSignedPerm_sigma, SignedPerm.coe_typeDSimpleRev_succ]

/-- Strand inclusion `TypeBQuotient (n + 1) →* TypeBQuotient (n + 2)` fixing `s0` and mapping
`sigma i` to `sigma i.castSucc`. -/
def strandIncl {n : ℕ} : TypeBQuotient (n + 1) →* TypeBQuotient (n + 2) :=
  liftFrom (fun _ ↦ s0 (by omega)) (fun i ↦ sigma i.castSucc)
    (fun _ ↦ s0_sq (by omega))
    (fun h ↦ by
      have hn1 : 1 ≤ n := by omega
      simpa only [Fin.castSucc_mk] using s0_sigma_braid (n := n + 2) (by omega))
    (fun _ {i} hi ↦ s0_comm_sigma (n := n + 2) (i := i.castSucc) (by simpa using hi))
    (fun {i j} h ↦ sigma_braid (by simpa using h))
    (fun {i j} h ↦ sigma_comm (by simpa using h))

/-- Action of `strandIncl` on `s0`. -/
@[simp, grind =]
theorem strandIncl_s0 {n : ℕ} :
    strandIncl (n := n) (s0 (by omega)) = s0 (by omega) := by
  rw [strandIncl, liftFrom_s0]

/-- Action of `strandIncl` on `sigma i`. -/
@[simp, grind =]
theorem strandIncl_sigma {n : ℕ} (i : Fin n) :
    strandIncl (sigma i) = sigma i.castSucc := by
  rw [strandIncl, liftFrom_sigma]

/-- Action of `strandIncl` on the images of standard Artin generators under `mk`. -/
theorem mk_strandIncl {n : ℕ} (i : Fin (n + 1)) :
    strandIncl (mk (n + 1) (TauCeti.ArtinGroup.gen (coxeterMatrixBRev (n + 1)) i)) =
      mk (n + 2) (TauCeti.ArtinGroup.gen (coxeterMatrixBRev (n + 2)) i.castSucc) := by
  rcases i with ⟨_ | k, hk⟩
  · have hcs : (⟨0, hk⟩ : Fin (n + 1)).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
    rw [← s0_def, strandIncl_s0, hcs, ← s0_def]
  · have hcs : (⟨k + 1, hk⟩ : Fin (n + 1)).castSucc =
        ⟨(⟨k, by omega⟩ : Fin n).castSucc.val + 1, by omega⟩ := Fin.ext rfl
    rw [← sigma_def ⟨k, by omega⟩, strandIncl_sigma, hcs, ← sigma_def]

/-- Compatibility of `strandIncl` with `TauCeti.BraidGroup.strandIncl` along `ofTypeABraid`. -/
theorem strandIncl_comp_ofTypeABraid (n : ℕ) :
    (strandIncl (n := n)).comp (ofTypeABraid (n + 1)) =
      (ofTypeABraid (n + 2)).comp TauCeti.BraidGroup.strandIncl := by
  apply TauCeti.BraidGroup.hom_ext
  intro i
  simp

end Homomorphisms

section Witnesses

/-- For all `0 < n`, the boundary involution `s0 hn` is nontrivial in `TypeBQuotient n`. -/
theorem s0_ne_one {n : ℕ} (hn : 0 < n) : s0 hn ≠ 1 := by
  intro h
  have hs := congrArg (toSignedPerm n) h
  rw [toSignedPerm_s0 hn, map_one] at hs
  exact SignedPerm.flipGen_ne_one ⟨0, hn⟩ hs

/-- For all `0 < n`, the boundary generator `s0 hn` has exact order `2` in `TypeBQuotient n`. -/
@[simp]
theorem orderOf_s0 {n : ℕ} (hn : 0 < n) : orderOf (s0 hn) = 2 :=
  orderOf_eq_prime (s0_sq hn) (s0_ne_one hn)

/-- Every braid generator `sigma i` is nontrivial in `TypeBQuotient n`. -/
theorem sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : sigma i ≠ 1 := by
  intro h
  have hs := congrArg (toSignedPerm n) h
  rw [toSignedPerm_sigma i, map_one] at hs
  exact SignedPerm.swapGen_ne_one i hs

/-- At `n = 0`, `TypeBQuotient 0` is trivial (`Subsingleton`). -/
theorem subsingleton_zero : Subsingleton (TypeBQuotient 0) := by
  refine ⟨fun x y ↦ ?_⟩
  have hid : MonoidHom.id (TypeBQuotient 0) = 1 :=
    hom_ext (fun hn ↦ by omega) (fun i ↦ i.elim0)
  exact (DFunLike.congr_fun hid x).trans (DFunLike.congr_fun hid y).symm

private def toZModTwoOne : TypeBQuotient 1 →* Multiplicative (ZMod 2) :=
  liftFrom (n := 1) (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)) (fun i ↦ i.elim0)
    (fun _ ↦ by rw [← ofAdd_nsmul]; decide) (fun h ↦ by omega)
    (fun _ {i} ↦ i.elim0) (fun {i} ↦ i.elim0) (fun {i} ↦ i.elim0)

private lemma zmod_two_eq_zero_or_one : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide

/-- At `n = 1`, `TypeBQuotient 1` is isomorphic to `Multiplicative (ZMod 2)`. -/
def rankOneEquiv : TypeBQuotient 1 ≃* Multiplicative (ZMod 2) where
  toFun := toZModTwoOne
  invFun z := if Multiplicative.toAdd z = 0 then 1 else s0 (n := 1) (by omega)
  left_inv x := by
    let φ : TypeBQuotient 1 →* TypeBQuotient 1 :=
      { toFun := fun y ↦
          if Multiplicative.toAdd (toZModTwoOne y) = 0 then 1 else s0 (n := 1) (by omega)
        map_one' := by simp
        map_mul' := fun a b ↦ by
          rw [map_mul, toAdd_mul]
          rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd (toZModTwoOne a)) with ha | ha <;>
          rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd (toZModTwoOne b)) with hb | hb <;>
          simp [ha, hb, show (1 + 1 : ZMod 2) = 0 by decide] }
    have hφ : φ = MonoidHom.id (TypeBQuotient 1) :=
      hom_ext (fun _ ↦ by simp [φ, toZModTwoOne]) (fun i ↦ i.elim0)
    exact DFunLike.congr_fun hφ x
  right_inv z := by
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd z) with hz | hz
    · rw [show z = 1 from Multiplicative.toAdd.injective hz]; simp
    · rw [show z = Multiplicative.ofAdd (1 : ZMod 2) from Multiplicative.toAdd.injective hz]
      simp [toZModTwoOne]
  map_mul' a b := map_mul toZModTwoOne a b

/-- `rankOneEquiv` maps the rank-$1$ generator `s0` to `Multiplicative.ofAdd (1 : ZMod 2)`. -/
@[simp, grind =]
theorem rankOneEquiv_s0 :
    rankOneEquiv (s0 (n := 1) (by omega)) = Multiplicative.ofAdd (1 : ZMod 2) := by
  change toZModTwoOne (s0 (n := 1) (by omega)) = _
  simp [toZModTwoOne]

/-- Explicit inverse evaluation of `rankOneEquiv.symm`. -/
@[simp, grind =]
theorem rankOneEquiv_symm_apply (z : Multiplicative (ZMod 2)) :
    rankOneEquiv.symm z =
      if Multiplicative.toAdd z = 0 then 1 else s0 (n := 1) (by omega) := (rfl)

/-- `rankOneEquiv.symm` sends `Multiplicative.ofAdd (1 : ZMod 2)` to `s0`. -/
theorem rankOneEquiv_symm_ofAdd_one :
    rankOneEquiv.symm (Multiplicative.ofAdd (1 : ZMod 2)) = s0 (n := 1) (by omega) := by
  simp [rankOneEquiv_symm_apply]

/-- Concrete rank-two witness: `s0` is nontrivial in `TypeBQuotient 2`. -/
theorem s0_ne_one_two : s0 (n := 2) (by omega) ≠ 1 := s0_ne_one (by omega)

/-- Concrete rank-one witness: `s0` is nontrivial in `TypeBQuotient 1`. -/
theorem s0_ne_one_one : s0 (n := 1) (by omega) ≠ 1 := s0_ne_one (by omega)

/-- Concrete rank-one order witness: `s0` has order `2` in `TypeBQuotient 1`. -/
theorem orderOf_s0_one : orderOf (s0 (n := 1) (by omega)) = 2 := orderOf_s0 (by omega)

/-- Non-commutativity witness at `n = 2`: `s0` and `sigma 0` do not commute in
`TypeBQuotient 2`. -/
theorem not_commute_s0_sigma_two :
    ¬ Commute (s0 (n := 2) (by omega)) (sigma (n := 2) ⟨0, by omega⟩) := by
  intro hcomm
  have h := congrArg (toSignedPerm 2) hcomm.eq
  simp only [map_mul, toSignedPerm_s0, toSignedPerm_sigma] at h
  exact SignedPerm.flipGen_zero_mul_swapGen_zero_ne_finTwo h

/-- Nontriviality witness for `ofTypeDBraid` at `n = 3`: the fork generator maps to a
nontrivial element of `TypeBQuotient 3`. -/
theorem ofTypeDBraid_three_nontrivial :
    (ofTypeDBraid (n := 3) (by omega) (TauCeti.ArtinGroup.gen _ 0)) ≠ 1 := by
  intro h
  have hs := congrArg (toSignedPerm 3) h
  rw [show (0 : Fin 3) = ⟨0, by omega⟩ from rfl, ofTypeDBraid_gen_zero (by omega),
    map_mul, map_mul, toSignedPerm_s0, toSignedPerm_sigma, map_one,
    flipGen_zero_mul_swapGen_zero_mul_flipGen_zero (by omega)] at hs
  exact SignedPerm.forkGen_ne_one (by omega) hs

end Witnesses

end TypeBQuotient
