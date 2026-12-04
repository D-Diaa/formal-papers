module

public import PaperLib.RepresentationTheory.WreathProduct.Hyperoctahedral.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RepresentationTheory.ClassicalGroups.Symplectic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.OrthogonalGroup
public import TauCeti.Topology.Algebra.SymplecticGroup
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Orthogonal and Symplectic Weingarten Calculus

Combinatorial, representation-theoretic, and Haar-integration foundations for the orthogonal group
$\mathrm{O}(N)$ and the compact symplectic group $\mathrm{Sp}(N)$:

- **Pairings and the hyperoctahedral pair stabilizer**: canonical pairings `CanonicalPairing d` of
  $\{0, \dots, 2d - 1\}$ as left coset representatives for $\mathfrak{S}_{2d} / \mathcal{H}_d$,
  where $\mathcal{H}_d$ is the centralizer of the base involution $(0\,1)\cdots(2d-2\;\,2d-1)$ of
  cardinality $2^d d!$.
- **Coset types and double cosets**: the partition `pairCosetType σ : d.Partition` of alternating
  cycles of $\{2r, 2r+1\}$ and $\{\sigma(2r), \sigma(2r+1)\}$, classifying double cosets
  $\mathcal{H}_d \tau \mathcal{H}_d$.
- **Pairing delta indicators, compact symplectic group, and odd-moment vanishing**: orthogonal
  pairing contractions `orthoPairingDelta`, symplectic Pfaffian-type contractions
  `sympPairingDelta`, the compact symplectic group `CompactSymplecticGroup N`, and odd-degree
  moment vanishing on $\mathrm{O}(N)$ and $\mathrm{Sp}(N)$.

## Main declarations

- `Weingarten.basePairing`, `Weingarten.IsCanonicalPairing`, `Weingarten.CanonicalPairing`:
  canonical pairings of `Fin (2 * d)`.
- `Weingarten.hyperoctahedralPairSubgroup`, `Weingarten.card_hyperoctahedralPairSubgroup`,
  `Weingarten.canonicalPairingEquivLeftCosets`: pair stabilizer
  $\mathcal{H}_d \le \mathfrak{S}_{2d}$ and left coset bijection
  $\mathrm{CanonicalPairing}(d) \simeq \mathfrak{S}_{2d} / \mathcal{H}_d$.
- `Weingarten.pairCosetType`, `Weingarten.cosetComponentCount`,
  `Weingarten.pairCosetType_eq_iff_mem_doubleCoset`: coset-type partition and double-coset theorem.
- `Weingarten.orthoPairingDelta`, `Weingarten.sympPairingDelta`,
  `Weingarten.CompactSymplecticGroup`,
  `Weingarten.integral_orthogonalGroup_prod_eq_zero_of_odd`,
  `Weingarten.integral_compactSymplecticGroup_prod_eq_zero_of_odd`: pairing indicators, compact
  symplectic group, and odd-moment vanishing.
-/

public section

open TauCeti PaperLib
open scoped Matrix BigOperators Pointwise

namespace Weingarten

/-! ### Pairings and hyperoctahedral pair stabilizer -/

/-- The base fixed-point-free involution on `Fin (2 * d)` swapping `2 * r` and `2 * r + 1` for
each `r : Fin d`. -/
def basePairing (d : ℕ) : Equiv.Perm (Fin (2 * d)) where
  toFun x :=
    if h : x.1 % 2 = 0 then ⟨x.1 + 1, by have hx := x.2; omega⟩
    else ⟨x.1 - 1, by have hx := x.2; omega⟩
  invFun x :=
    if h : x.1 % 2 = 0 then ⟨x.1 + 1, by have hx := x.2; omega⟩
    else ⟨x.1 - 1, by have hx := x.2; omega⟩
  left_inv x := by
    ext
    have hx := x.2
    simp only [apply_dite Fin.val]
    split_ifs <;> omega
  right_inv x := by
    ext
    have hx := x.2
    simp only [apply_dite Fin.val]
    split_ifs <;> omega

/-- Evaluating `basePairing d` on an even index `2 * r`. -/
@[simp, grind =]
theorem basePairing_two_mul (d : ℕ) (r : Fin d) :
    basePairing d ⟨2 * r, by omega⟩ = ⟨2 * r + 1, by omega⟩ := by
  ext
  simp [basePairing]

/-- Evaluating `basePairing d` on an odd index `2 * r + 1`. -/
@[simp, grind =]
theorem basePairing_two_mul_add_one (d : ℕ) (r : Fin d) :
    basePairing d ⟨2 * r + 1, by omega⟩ = ⟨2 * r, by omega⟩ := by
  ext
  simp [basePairing]

/-- `basePairing d` is an involution on points. -/
@[simp, grind =]
theorem basePairing_apply_apply (d : ℕ) (x : Fin (2 * d)) :
    basePairing d (basePairing d x) = x :=
  (basePairing d).left_inv x

/-- `basePairing d` squares to `1`. -/
@[simp, grind =]
theorem basePairing_mul_self (d : ℕ) : basePairing d * basePairing d = 1 := by
  ext x
  exact congrArg Fin.val (basePairing_apply_apply d x)

/-- The inverse of `basePairing d` is `basePairing d`. -/
@[simp, grind =]
theorem basePairing_inv (d : ℕ) : (basePairing d)⁻¹ = basePairing d :=
  inv_eq_iff_mul_eq_one.mpr (basePairing_mul_self d)

/-- `basePairing d` has no fixed points. -/
theorem basePairing_ne_self (d : ℕ) (x : Fin (2 * d)) : basePairing d x ≠ x := by
  intro h
  have hval := congrArg Fin.val h
  simp only [basePairing, Equiv.coe_fn_mk, apply_dite Fin.val] at hval
  split_ifs at hval <;> omega

private lemma perm_inv_apply_self {α : Type*} (p : Equiv.Perm α) (x : α) : p⁻¹ (p x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq]

private lemma perm_apply_inv_self {α : Type*} (p : Equiv.Perm α) (x : α) : p (p⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]

/-- A permutation `σ : Equiv.Perm (Fin (2 * d))` is a canonical pairing if each pair is ordered
(`σ (2 * r) < σ (2 * r + 1)`) and the left endpoints increase (`σ (2 * r) < σ (2 * s)` for
`r < s`). -/
def IsCanonicalPairing {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) : Prop :=
  (∀ r : Fin d, σ ⟨2 * r, by omega⟩ < σ ⟨2 * r + 1, by omega⟩) ∧
    ∀ r s : Fin d, r < s → σ ⟨2 * r, by omega⟩ < σ ⟨2 * s, by omega⟩

theorem isCanonicalPairing_def {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    IsCanonicalPairing σ ↔
      (∀ r : Fin d, σ ⟨2 * r, by omega⟩ < σ ⟨2 * r + 1, by omega⟩) ∧
        ∀ r s : Fin d, r < s → σ ⟨2 * r, by omega⟩ < σ ⟨2 * s, by omega⟩ :=
  Iff.rfl

/-- The identity permutation is a canonical pairing. -/
theorem isCanonicalPairing_one (d : ℕ) : IsCanonicalPairing (1 : Equiv.Perm (Fin (2 * d))) := by
  refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
  · simp [Fin.lt_def]
  · simp only [Equiv.Perm.coe_one, id_eq, Fin.lt_def]
    omega

/-- The subtype of canonical pairings of `Fin (2 * d)`. -/
abbrev CanonicalPairing (d : ℕ) : Type :=
  {σ : Equiv.Perm (Fin (2 * d)) // IsCanonicalPairing σ}

instance (d : ℕ) : Inhabited (CanonicalPairing d) :=
  ⟨⟨1, isCanonicalPairing_one d⟩⟩

noncomputable instance (d : ℕ) : Fintype (CanonicalPairing d) := by
  classical
  exact Subtype.fintype IsCanonicalPairing

/-- Extensionality for `CanonicalPairing d`. -/
@[ext]
theorem CanonicalPairing.ext {d : ℕ} {σ τ : CanonicalPairing d} (h : σ.1 = τ.1) : σ = τ :=
  Subtype.ext h

/-- The hyperoctahedral pair stabilizer $\mathcal{H}_d \le \mathfrak{S}_{2d}$, defined as the
centralizer of `basePairing d`. -/
def hyperoctahedralPairSubgroup (d : ℕ) : Subgroup (Equiv.Perm (Fin (2 * d))) :=
  Subgroup.centralizer {basePairing d}

/-- Membership in `hyperoctahedralPairSubgroup d` is commutation with `basePairing d`. -/
theorem mem_hyperoctahedralPairSubgroup_iff {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))} :
    ζ ∈ hyperoctahedralPairSubgroup d ↔ Commute (basePairing d) ζ := by
  simp [hyperoctahedralPairSubgroup, Subgroup.mem_centralizer_iff, Commute, SemiconjBy]

/-- Swapping `2 * r` and `2 * r + 1` belongs to `hyperoctahedralPairSubgroup d`. -/
theorem swap_two_mul_mem_hyperoctahedralPairSubgroup {d : ℕ} (r : Fin d) :
    Equiv.swap ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ ∈ hyperoctahedralPairSubgroup d := by
  rw [mem_hyperoctahedralPairSubgroup_iff]
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hx0 : x = ⟨2 * r, by omega⟩
  · subst hx0
    simp
  · by_cases hx1 : x = ⟨2 * r + 1, by omega⟩
    · subst hx1
      simp
    · have hbx0 : basePairing d x ≠ ⟨2 * r, by omega⟩ := fun h ↦ hx1 <| by
        simpa using congrArg (basePairing d) h
      have hbx1 : basePairing d x ≠ ⟨2 * r + 1, by omega⟩ := fun h ↦ hx0 <| by
        simpa using congrArg (basePairing d) h
      rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_of_ne_of_ne hbx0 hbx1]

/-- Simultaneously swapping `2 * r ↔ 2 * s` and `2 * r + 1 ↔ 2 * s + 1` belongs to
`hyperoctahedralPairSubgroup d`. -/
theorem swap_pair_mem_hyperoctahedralPairSubgroup {d : ℕ} (r s : Fin d) :
    Equiv.swap ⟨2 * r, by omega⟩ ⟨2 * s, by omega⟩ *
      Equiv.swap ⟨2 * r + 1, by omega⟩ ⟨2 * s + 1, by omega⟩ ∈
        hyperoctahedralPairSubgroup d := by
  rw [mem_hyperoctahedralPairSubgroup_iff]
  refine Equiv.Perm.ext fun x ↦ ?_
  let a0 : Fin (2 * d) := ⟨2 * r, by omega⟩
  let b0 : Fin (2 * d) := ⟨2 * s, by omega⟩
  let a1 : Fin (2 * d) := ⟨2 * r + 1, by omega⟩
  let b1 : Fin (2 * d) := ⟨2 * s + 1, by omega⟩
  have hba0 : basePairing d a0 = a1 := basePairing_two_mul d r
  have hba1 : basePairing d a1 = a0 := basePairing_two_mul_add_one d r
  have hbb0 : basePairing d b0 = b1 := basePairing_two_mul d s
  have hbb1 : basePairing d b1 = b0 := basePairing_two_mul_add_one d s
  have ha01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
  have ha0b1 : a0 ≠ b1 := by simp [a0, b1, Fin.ext_iff]; omega
  have hb0a1 : b0 ≠ a1 := by simp [b0, a1, Fin.ext_iff]; omega
  have hb01 : b0 ≠ b1 := by simp [b0, b1, Fin.ext_iff]
  simp only [Equiv.Perm.mul_apply]
  change basePairing d ((Equiv.swap a0 b0) ((Equiv.swap a1 b1) x)) =
    (Equiv.swap a0 b0) ((Equiv.swap a1 b1) (basePairing d x))
  by_cases hxa0 : x = a0
  · subst hxa0
    rw [hba0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha0b1.symm hb01.symm,
      Equiv.swap_apply_of_ne_of_ne ha01 ha0b1, Equiv.swap_apply_left, hbb0]
  · by_cases hxb0 : x = b0
    · subst hxb0
      rw [hbb0, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha01.symm hb0a1.symm,
        Equiv.swap_apply_of_ne_of_ne hb0a1 hb01, Equiv.swap_apply_right, hba0]
    · by_cases hxa1 : x = a1
      · subst hxa1
        rw [hba1, Equiv.swap_apply_of_ne_of_ne ha01 ha0b1, Equiv.swap_apply_left,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha0b1.symm hb01.symm, hbb1]
      · by_cases hxb1 : x = b1
        · subst hxb1
          rw [hbb1, Equiv.swap_apply_of_ne_of_ne hb0a1 hb01, Equiv.swap_apply_right,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha01.symm hb0a1.symm, hba1]
        · have hbxa0 : basePairing d x ≠ a0 := fun h ↦ hxa1 <| by
            simpa [hba0] using congrArg (basePairing d) h
          have hbxb0 : basePairing d x ≠ b0 := fun h ↦ hxb1 <| by
            simpa [hbb0] using congrArg (basePairing d) h
          have hbxa1 : basePairing d x ≠ a1 := fun h ↦ hxa0 <| by
            simpa [hba1] using congrArg (basePairing d) h
          have hbxb1 : basePairing d x ≠ b1 := fun h ↦ hxb0 <| by
            simpa [hbb1] using congrArg (basePairing d) h
          rw [Equiv.swap_apply_of_ne_of_ne hbxa1 hbxb1, Equiv.swap_apply_of_ne_of_ne hbxa0 hbxb0,
            Equiv.swap_apply_of_ne_of_ne hxa1 hxb1, Equiv.swap_apply_of_ne_of_ne hxa0 hxb0]

/-- Canonical bijection `Fin d × Bool ≃ Fin (2 * d)` sending `(r, false)` to `2 * r` and
`(r, true)` to `2 * r + 1`. -/
def pairIndexEquiv (d : ℕ) : Fin d × Bool ≃ Fin (2 * d) where
  toFun p := if p.2 then ⟨2 * p.1 + 1, by omega⟩ else ⟨2 * p.1, by omega⟩
  invFun x := (⟨x.1 / 2, by omega⟩, decide (x.1 % 2 = 1))
  left_inv := by
    rintro ⟨r, b⟩
    cases b <;> ext <;> simp; omega
  right_inv x := by
    ext
    have hx := x.2
    dsimp only
    split_ifs <;> simp_all <;> omega

private lemma pairIndexEquiv_not (d : ℕ) (r : Fin d) (b : Bool) :
    pairIndexEquiv d (r, !b) = basePairing d (pairIndexEquiv d (r, b)) := by
  cases b <;> simp [pairIndexEquiv]

private lemma perm_bool_cases (e : Equiv.Perm Bool) : e = 1 ∨ e = Equiv.swap false true := by
  revert e; decide

/-- Multiplicative isomorphism identifying `Hyperoctahedral d` with
`hyperoctahedralPairSubgroup d`. -/
noncomputable def hyperoctahedralPairSubgroupMulEquiv (d : ℕ) :
    Hyperoctahedral d ≃* hyperoctahedralPairSubgroup d where
  toFun g := ⟨(pairIndexEquiv d).permCongr (Hyperoctahedral.imprimitiveHom d g), by
    rw [mem_hyperoctahedralPairSubgroup_iff]
    refine Equiv.Perm.ext fun x ↦ ?_
    obtain ⟨⟨r, b⟩, rfl⟩ := (pairIndexEquiv d).surjective x
    have hnot : Hyperoctahedral.imprimitiveHom d g (r, !b) =
        (g.right r, !(g.left (g.right r)) b) := by
      simp only [Hyperoctahedral.imprimitiveHom_apply, Prod.mk.injEq, true_and]
      rcases perm_bool_cases (g.left (g.right r)) with h1 | h2
      · simp [h1]
      · cases b <;> simp [h2]
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, ← pairIndexEquiv_not,
      Equiv.symm_apply_apply, hnot, Hyperoctahedral.imprimitiveHom_apply]⟩
  invFun ζ :=
    (MonoidHom.ofInjective (Hyperoctahedral.imprimitiveHom_injective d)).symm
      ⟨(pairIndexEquiv d).symm.permCongr ζ.1, by
        rw [Hyperoctahedral.mem_range_imprimitiveHom_iff]
        intro r b
        have hcomm := Equiv.Perm.congr_fun ((mem_hyperoctahedralPairSubgroup_iff).mp ζ.2)
          (pairIndexEquiv d (r, b))
        simp only [Equiv.Perm.mul_apply] at hcomm
        have h1 : ζ.1 (pairIndexEquiv d (r, !b)) =
            basePairing d (ζ.1 (pairIndexEquiv d (r, b))) := by
          rw [pairIndexEquiv_not, ← hcomm]
        have h2 := congrArg (pairIndexEquiv d).symm h1
        simp only [Equiv.permCongr_apply, Equiv.symm_symm] at h2 ⊢
        rw [h2]
        obtain ⟨⟨s, c⟩, hsc⟩ := (pairIndexEquiv d).surjective (ζ.1 (pairIndexEquiv d (r, b)))
        rw [← hsc, ← pairIndexEquiv_not, Equiv.symm_apply_apply, Equiv.symm_apply_apply]⟩
  left_inv g := by
    apply Hyperoctahedral.imprimitiveHom_injective d
    change (MonoidHom.ofInjective (Hyperoctahedral.imprimitiveHom_injective d) _).1 = _
    rw [MulEquiv.apply_symm_apply]
    ext ⟨r, b⟩ <;> simp [Equiv.permCongr_apply]
  right_inv ζ := by
    ext x
    simp [Equiv.permCongr_apply]
  map_mul' g h := by
    ext x
    simp [map_mul, Equiv.permCongr_apply]

noncomputable instance (d : ℕ) : Fintype (hyperoctahedralPairSubgroup d) :=
  Fintype.ofEquiv _ (hyperoctahedralPairSubgroupMulEquiv d).toEquiv

/-- The cardinality of `hyperoctahedralPairSubgroup d` is $2^d d!$. -/
theorem card_hyperoctahedralPairSubgroup (d : ℕ) :
    Fintype.card (hyperoctahedralPairSubgroup d) = 2 ^ d * d.factorial := by
  rw [← Fintype.card_congr (hyperoctahedralPairSubgroupMulEquiv d).toEquiv,
    Hyperoctahedral.card_eq]

/-! ### Canonical pairings as left coset representatives -/

private def orientPairPerm {d : ℕ} (π : Equiv.Perm (Fin (2 * d))) : Equiv.Perm (Fin (2 * d)) :=
  (pairIndexEquiv d).permCongr
    { toFun := fun p ↦
        (p.1, if π ⟨2 * p.1 + 1, by omega⟩ < π ⟨2 * p.1, by omega⟩ then !p.2 else p.2)
      invFun := fun p ↦
        (p.1, if π ⟨2 * p.1 + 1, by omega⟩ < π ⟨2 * p.1, by omega⟩ then !p.2 else p.2)
      left_inv := fun ⟨r, b⟩ ↦ by dsimp only; split_ifs <;> cases b <;> rfl
      right_inv := fun ⟨r, b⟩ ↦ by dsimp only; split_ifs <;> cases b <;> rfl }

private lemma orientPairPerm_mem {d : ℕ} (π : Equiv.Perm (Fin (2 * d))) :
    orientPairPerm π ∈ hyperoctahedralPairSubgroup d := by
  rw [mem_hyperoctahedralPairSubgroup_iff]
  ext x
  obtain ⟨⟨r, b⟩, rfl⟩ := (pairIndexEquiv d).surjective x
  simp only [Equiv.Perm.mul_apply, orientPairPerm, Equiv.permCongr_apply, Equiv.coe_fn_mk,
    Equiv.symm_apply_apply, ← pairIndexEquiv_not]
  split_ifs <;> cases b <;> rfl

private lemma mul_orientPairPerm_pair_lt {d : ℕ} (π : Equiv.Perm (Fin (2 * d))) (r : Fin d) :
    (π * orientPairPerm π) ⟨2 * r, by omega⟩ < (π * orientPairPerm π) ⟨2 * r + 1, by omega⟩ := by
  have hev : (⟨2 * r, by omega⟩ : Fin (2 * d)) = pairIndexEquiv d (r, false) := by
    simp [pairIndexEquiv]
  have hodd : (⟨2 * r + 1, by omega⟩ : Fin (2 * d)) = pairIndexEquiv d (r, true) := by
    simp [pairIndexEquiv]
  simp only [Equiv.Perm.mul_apply, hev, hodd, orientPairPerm, Equiv.permCongr_apply,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  split_ifs with hlt
  · simpa [pairIndexEquiv] using hlt
  · have hle : π ⟨2 * r, by omega⟩ ≤ π ⟨2 * r + 1, by omega⟩ := not_lt.mp hlt
    have hne : π ⟨2 * r, by omega⟩ ≠ π ⟨2 * r + 1, by omega⟩ :=
      π.injective.ne (by simp [Fin.ext_iff])
    simpa [pairIndexEquiv] using lt_of_le_of_ne hle hne

private def blockPermOfFinPerm {d : ℕ} (q : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (2 * d)) :=
  (pairIndexEquiv d).permCongr (Equiv.prodCongr q (Equiv.refl Bool))

private lemma blockPermOfFinPerm_mem {d : ℕ} (q : Equiv.Perm (Fin d)) :
    blockPermOfFinPerm q ∈ hyperoctahedralPairSubgroup d := by
  rw [mem_hyperoctahedralPairSubgroup_iff]
  ext x
  obtain ⟨⟨r, b⟩, rfl⟩ := (pairIndexEquiv d).surjective x
  simp [blockPermOfFinPerm, Equiv.permCongr_apply, ← pairIndexEquiv_not]

private lemma blockPermOfFinPerm_two_mul {d : ℕ} (q : Equiv.Perm (Fin d)) (r : Fin d) :
    blockPermOfFinPerm q ⟨2 * r, by omega⟩ = ⟨2 * q r, by omega⟩ := by
  have hev : (⟨2 * r, by omega⟩ : Fin (2 * d)) = pairIndexEquiv d (r, false) := by
    simp only [pairIndexEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  rw [hev, blockPermOfFinPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  simp [pairIndexEquiv]

private lemma blockPermOfFinPerm_two_mul_add_one {d : ℕ} (q : Equiv.Perm (Fin d)) (r : Fin d) :
    blockPermOfFinPerm q ⟨2 * r + 1, by omega⟩ = ⟨2 * q r + 1, by omega⟩ := by
  have hodd : (⟨2 * r + 1, by omega⟩ : Fin (2 * d)) = pairIndexEquiv d (r, true) := by
    simp only [pairIndexEquiv, Equiv.coe_fn_mk, ↓reduceIte]
  rw [hodd, blockPermOfFinPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  simp [pairIndexEquiv]

private def sortPairPerm {d : ℕ} (π₁ : Equiv.Perm (Fin (2 * d))) : Equiv.Perm (Fin d) :=
  Tuple.sort (fun r : Fin d ↦ π₁ ⟨2 * r, by omega⟩)

private lemma sortPairPerm_strictMono {d : ℕ} (π₁ : Equiv.Perm (Fin (2 * d))) :
    StrictMono (fun r : Fin d ↦ π₁ ⟨2 * sortPairPerm π₁ r, by omega⟩) := by
  have hmono : Monotone (fun r : Fin d ↦ π₁ ⟨2 * sortPairPerm π₁ r, by omega⟩) :=
    Tuple.monotone_sort (fun r : Fin d ↦ π₁ ⟨2 * r, by omega⟩)
  refine hmono.strictMono_of_injective fun r s hrs ↦ ?_
  have h1 := π₁.injective hrs
  simp only [Fin.mk.injEq] at h1
  apply (sortPairPerm π₁).injective
  ext; omega

/-- The unique canonical pairing in the left coset `π * hyperoctahedralPairSubgroup d`. -/
noncomputable def canonicalPairingOfPerm {d : ℕ} (π : Equiv.Perm (Fin (2 * d))) :
    CanonicalPairing d :=
  let π₁ := π * orientPairPerm π
  let q := sortPairPerm π₁
  ⟨π₁ * blockPermOfFinPerm q, by
    refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
    · simp only [Equiv.Perm.mul_apply, blockPermOfFinPerm_two_mul,
        blockPermOfFinPerm_two_mul_add_one]
      exact mul_orientPairPerm_pair_lt π (q r)
    · simp only [Equiv.Perm.mul_apply, blockPermOfFinPerm_two_mul]
      exact sortPairPerm_strictMono π₁ hrs⟩

/-- `canonicalPairingOfPerm π` lies in the same left coset of `hyperoctahedralPairSubgroup d`
as `π`. -/
theorem canonicalPairingOfPerm_spec {d : ℕ} (π : Equiv.Perm (Fin (2 * d))) :
    (canonicalPairingOfPerm π).1⁻¹ * π ∈ hyperoctahedralPairSubgroup d := by
  have hmem : orientPairPerm π * blockPermOfFinPerm (sortPairPerm (π * orientPairPerm π)) ∈
      hyperoctahedralPairSubgroup d :=
    mul_mem (orientPairPerm_mem π) (blockPermOfFinPerm_mem _)
  have hinv := inv_mem hmem
  convert hinv using 1
  simp [canonicalPairingOfPerm, mul_assoc]

private lemma strictMono_perm_fin_eq_one {d : ℕ} (q : Equiv.Perm (Fin d)) (hq : StrictMono q) :
    q = 1 := by
  ext r
  have hle1 : ∀ k (hk : k < d), k ≤ (q ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : q ⟨k, by omega⟩ < q ⟨k + 1, hk⟩ := hq (by simp [Fin.lt_def])
      have hk1 := ih (by omega)
      omega
  have hle2 : ∀ m (hm : m < d), (q ⟨d - 1 - m, by omega⟩).1 ≤ d - 1 - m := by
    intro m
    induction m with
    | zero =>
      intro hm
      have := (q ⟨d - 1 - 0, by omega⟩).2
      omega
    | succ m ih =>
      intro hm
      have hlt : q ⟨d - 1 - (m + 1), by omega⟩ < q ⟨d - 1 - m, by omega⟩ :=
        hq (by simp only [Fin.lt_def]; omega)
      have hm1 := ih (by omega)
      omega
  have hr := r.2
  have h1 := hle1 r.1 hr
  have hr' : (⟨r.1, hr⟩ : Fin d) = r := Fin.ext rfl
  rw [hr'] at h1
  have h2 := hle2 (d - 1 - r.1) (by omega)
  have hsub : d - 1 - (d - 1 - r.1) = r.1 := by omega
  have hfin : (⟨d - 1 - (d - 1 - r.1), by omega⟩ : Fin d) = r := Fin.ext hsub
  rw [hfin, hsub] at h2
  simp only [Equiv.Perm.coe_one, id_eq]
  omega

/-- Two canonical pairings in the same left coset of `hyperoctahedralPairSubgroup d` are equal. -/
theorem canonicalPairing_eq_of_mem_leftCoset {d : ℕ} {σ τ : CanonicalPairing d}
    (h : τ.1⁻¹ * σ.1 ∈ hyperoctahedralPairSubgroup d) : σ = τ := by
  set ζ : Equiv.Perm (Fin (2 * d)) := τ.1⁻¹ * σ.1
  have hσ : σ.1 = τ.1 * ζ := by simp [ζ]
  have hcomm := (mem_hyperoctahedralPairSubgroup_iff).mp h
  have hpair (r : Fin d) :
      ∃ s : Fin d, σ.1 ⟨2 * r, by omega⟩ = τ.1 ⟨2 * s, by omega⟩ ∧
        σ.1 ⟨2 * r + 1, by omega⟩ = τ.1 ⟨2 * s + 1, by omega⟩ := by
    obtain ⟨⟨s, b⟩, hsb⟩ := (pairIndexEquiv d).surjective (ζ ⟨2 * r, by omega⟩)
    have hsb' : ζ ⟨2 * r, by omega⟩ = pairIndexEquiv d (s, b) := hsb.symm
    have hcomm_r := Equiv.Perm.congr_fun hcomm ⟨2 * r, by omega⟩
    simp only [Equiv.Perm.mul_apply, basePairing_two_mul] at hcomm_r
    have hζ1 : ζ ⟨2 * r + 1, by omega⟩ = basePairing d (ζ ⟨2 * r, by omega⟩) := hcomm_r.symm
    refine ⟨s, ?_⟩
    cases b
    · have h0 : ζ ⟨2 * r, by omega⟩ = ⟨2 * s, by omega⟩ := by
        simpa [pairIndexEquiv] using hsb'
      have h1 : ζ ⟨2 * r + 1, by omega⟩ = ⟨2 * s + 1, by omega⟩ := by
        rw [hζ1, h0, basePairing_two_mul]
      simp [hσ, h0, h1]
    · have h0 : ζ ⟨2 * r, by omega⟩ = ⟨2 * s + 1, by omega⟩ := by
        simpa [pairIndexEquiv] using hsb'
      have h1 : ζ ⟨2 * r + 1, by omega⟩ = ⟨2 * s, by omega⟩ := by
        rw [hζ1, h0, basePairing_two_mul_add_one]
      have hltσ : σ.1 ⟨2 * r, by omega⟩ < σ.1 ⟨2 * r + 1, by omega⟩ := σ.2.1 r
      have hltτ : τ.1 ⟨2 * s, by omega⟩ < τ.1 ⟨2 * s + 1, by omega⟩ := τ.2.1 s
      simp only [hσ, Equiv.Perm.mul_apply, h0, h1] at hltσ
      exact absurd (lt_trans hltσ hltτ) (lt_irrefl _)
  choose q hq0 hq1 using hpair
  have hq_inj : Function.Injective q := by
    intro r₁ r₂ hr
    have h0 := (hq0 r₁).trans (hr ▸ (hq0 r₂).symm)
    have h0' := σ.1.injective h0
    simp only [Fin.mk.injEq] at h0'
    ext; omega
  let qPerm : Equiv.Perm (Fin d) := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hq_inj)
  have hq_mono : StrictMono qPerm := by
    intro r s hrs
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have h1 := τ.2.2 (qPerm s) (qPerm r) hlt
      change τ.1 ⟨2 * q s, by omega⟩ < τ.1 ⟨2 * q r, by omega⟩ at h1
      rw [← hq0 s, ← hq0 r] at h1
      exact absurd (lt_trans (σ.2.2 r s hrs) h1) (lt_irrefl _)
    · exact hrs.ne (hq_inj (congrArg id heq).symm)
  have hq_one : qPerm = 1 := strictMono_perm_fin_eq_one qPerm hq_mono
  have hq_id (r : Fin d) : q r = r := Equiv.Perm.congr_fun hq_one r
  have hζ_one : ζ = 1 := by
    ext x
    by_cases hx : x.1 % 2 = 0
    · let r : Fin d := ⟨x.1 / 2, by omega⟩
      have hxr : x = ⟨2 * r, by omega⟩ := by ext; simp [r]; omega
      rw [hxr]
      have h2 := hq0 r
      rw [hq_id r, hσ, Equiv.Perm.mul_apply] at h2
      have h3 := τ.1.injective h2
      simpa using congrArg Fin.val h3
    · let r : Fin d := ⟨x.1 / 2, by omega⟩
      have hxr : x = ⟨2 * r + 1, by omega⟩ := by ext; simp [r]; omega
      rw [hxr]
      have h2 := hq1 r
      rw [hq_id r, hσ, Equiv.Perm.mul_apply] at h2
      have h3 := τ.1.injective h2
      simpa using congrArg Fin.val h3
  ext x
  simp [hσ, hζ_one]

/-- Every canonical pairing equals `canonicalPairingOfPerm` of itself. -/
@[simp]
theorem canonicalPairingOfPerm_eq_self {d : ℕ} (σ : CanonicalPairing d) :
    canonicalPairingOfPerm σ.1 = σ :=
  (canonicalPairing_eq_of_mem_leftCoset (canonicalPairingOfPerm_spec σ.1)).symm

/-- Canonical pairings form a complete set of left coset representatives for
`Equiv.Perm (Fin (2 * d)) ⧸ hyperoctahedralPairSubgroup d`. -/
@[expose] noncomputable def canonicalPairingEquivLeftCosets (d : ℕ) :
    CanonicalPairing d ≃ Equiv.Perm (Fin (2 * d)) ⧸ hyperoctahedralPairSubgroup d where
  toFun σ := QuotientGroup.mk σ.1
  invFun q := Quotient.liftOn' q canonicalPairingOfPerm fun π₁ π₂ hrel ↦ by
    rw [QuotientGroup.leftRel_apply] at hrel
    apply canonicalPairing_eq_of_mem_leftCoset
    have h1 := canonicalPairingOfPerm_spec π₁
    have h2 := canonicalPairingOfPerm_spec π₂
    have h3 : ((canonicalPairingOfPerm π₂).1⁻¹ * π₂) * (π₁⁻¹ * π₂)⁻¹ *
        ((canonicalPairingOfPerm π₁).1⁻¹ * π₁)⁻¹ ∈ hyperoctahedralPairSubgroup d :=
      mul_mem (mul_mem h2 (inv_mem hrel)) (inv_mem h1)
    have heq : ((canonicalPairingOfPerm π₂).1⁻¹ * π₂) * (π₁⁻¹ * π₂)⁻¹ *
        ((canonicalPairingOfPerm π₁).1⁻¹ * π₁)⁻¹ =
        (canonicalPairingOfPerm π₂).1⁻¹ * (canonicalPairingOfPerm π₁).1 := by
      simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    rwa [heq] at h3
  left_inv σ := canonicalPairingOfPerm_eq_self σ
  right_inv q := by
    induction q using Quotient.inductionOn' with
    | h π =>
      change QuotientGroup.mk (canonicalPairingOfPerm π).1 = QuotientGroup.mk π
      rw [QuotientGroup.eq]
      exact canonicalPairingOfPerm_spec π

/-- Evaluating `canonicalPairingEquivLeftCosets d` sends `σ` to its left coset. -/
@[simp]
theorem canonicalPairingEquivLeftCosets_apply (d : ℕ) (σ : CanonicalPairing d) :
    canonicalPairingEquivLeftCosets d σ = QuotientGroup.mk σ.1 :=
  rfl

/-- Evaluating the inverse of `canonicalPairingEquivLeftCosets d` on a left coset. -/
@[simp]
theorem canonicalPairingEquivLeftCosets_symm_mk (d : ℕ) (π : Equiv.Perm (Fin (2 * d))) :
    (canonicalPairingEquivLeftCosets d).symm (QuotientGroup.mk π) = canonicalPairingOfPerm π :=
  rfl

/-- The number of canonical pairings of `Fin (2 * d)` is $(2d)! / (2^d d!)$. -/
theorem card_canonicalPairing (d : ℕ) :
    Fintype.card (CanonicalPairing d) = (2 * d).factorial / (2 ^ d * d.factorial) := by
  have h1 := Nat.card_congr (canonicalPairingEquivLeftCosets d)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (hyperoctahedralPairSubgroup d)
  rw [← h1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin, card_hyperoctahedralPairSubgroup] at h2
  rw [h2, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.pow_pos (by decide)) d.factorial_pos)]

/-! ### Pair coset type and double-coset classification -/

/-- The alternating-edge product permutation `(σ * b₀ * σ⁻¹) * b₀` on `Fin (2 * d)`, where
`b₀ = basePairing d`. -/
def cosetLoopPerm {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) : Equiv.Perm (Fin (2 * d)) :=
  (σ * basePairing d * σ⁻¹) * basePairing d

/-- Definitional expansion of `Weingarten.cosetLoopPerm`. -/
theorem cosetLoopPerm_def {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    cosetLoopPerm σ = (σ * basePairing d * σ⁻¹) * basePairing d := by
  unfold cosetLoopPerm
  rfl

private lemma basePairing_semiconjBy_cosetLoopPerm {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    SemiconjBy (basePairing d) (cosetLoopPerm σ) (cosetLoopPerm σ)⁻¹ := by
  ext x
  simp [cosetLoopPerm, Equiv.Perm.mul_apply, mul_assoc]

private lemma basePairing_zpow_cosetLoopPerm {d : ℕ} (σ : Equiv.Perm (Fin (2 * d)))
    (k : ℤ) (x : Fin (2 * d)) :
    basePairing d ((cosetLoopPerm σ ^ k) x) = (cosetLoopPerm σ ^ (-k)) (basePairing d x) := by
  have hsemi := (basePairing_semiconjBy_cosetLoopPerm σ).zpow_right k
  have h := Equiv.Perm.congr_fun hsemi x
  simpa [zpow_neg] using h

private lemma disjoint_sameCycle_basePairing {d : ℕ} (σ : Equiv.Perm (Fin (2 * d)))
    (x y : Fin (2 * d)) :
    ¬ (Equiv.Perm.SameCycle (cosetLoopPerm σ) x y ∧
      Equiv.Perm.SameCycle (cosetLoopPerm σ) (basePairing d x) y) := by
  rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  have hmn : (cosetLoopPerm σ ^ (m - n)) x = basePairing d x := by
    rw [sub_eq_add_neg, add_comm m (-n), zpow_add, Equiv.Perm.mul_apply, hm, ← hn, zpow_neg,
      perm_inv_apply_self]
  rcases Int.emod_two_eq_zero_or_one (m - n) with h0 | h1
  · have hdiv : m - n = 2 * ((m - n) / 2) := by omega
    set q : ℤ := (m - n) / 2
    set z : Fin (2 * d) := (cosetLoopPerm σ ^ q) x
    have hexp : -q + (m - n) = q := by omega
    have hbz : basePairing d z = z := by
      dsimp only [z]
      rw [basePairing_zpow_cosetLoopPerm, ← hmn, ← Equiv.Perm.mul_apply, ← zpow_add, hexp]
    exact basePairing_ne_self d z hbz
  · have hdiv : m - n = 2 * ((m - n) / 2) + 1 := by omega
    set q : ℤ := (m - n) / 2
    set z : Fin (2 * d) := (cosetLoopPerm σ ^ q) x
    have hbz : basePairing d z = (cosetLoopPerm σ) z := by
      dsimp only [z]
      rw [basePairing_zpow_cosetLoopPerm, ← hmn, ← Equiv.Perm.mul_apply, ← zpow_add]
      have hexp : -q + (m - n) = 1 + q := by omega
      rw [hexp, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    have hfix : basePairing d (σ⁻¹ (basePairing d z)) = σ⁻¹ (basePairing d z) := by
      have h1' := congrArg (σ⁻¹ : Equiv.Perm (Fin (2 * d))) hbz
      simpa [cosetLoopPerm, Equiv.Perm.mul_apply] using h1'.symm
    exact basePairing_ne_self d _ hfix

private def cosetComponentSetoid {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    Setoid (Fin (2 * d)) where
  r x y := Equiv.Perm.SameCycle (cosetLoopPerm σ) x y ∨
    Equiv.Perm.SameCycle (cosetLoopPerm σ) (basePairing d x) y
  iseqv :=
    { refl := fun x ↦ Or.inl (Equiv.Perm.SameCycle.refl _ x)
      symm := by
        intro x y h
        rcases h with h | ⟨k, hk⟩
        · exact Or.inl h.symm
        · refine Or.inr ⟨k, ?_⟩
          have h1 := congrArg (basePairing d) hk
          rw [basePairing_zpow_cosetLoopPerm, basePairing_apply_apply] at h1
          calc
            (cosetLoopPerm σ ^ k) (basePairing d y)
              = (cosetLoopPerm σ ^ k) ((cosetLoopPerm σ ^ (-k)) x) := by rw [h1]
            _ = (cosetLoopPerm σ ^ (k + -k)) x := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
            _ = x := by simp
      trans := by
        intro x y z hxy hyz
        rcases hxy with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases hyz with hyz | ⟨m, hm⟩
        · exact Or.inl (Equiv.Perm.SameCycle.trans ⟨k, hk⟩ hyz)
        · refine Or.inr ⟨m - k, ?_⟩
          have h1 := congrArg (basePairing d) hk
          rw [basePairing_zpow_cosetLoopPerm] at h1
          rw [sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, h1, hm]
        · exact Or.inr (Equiv.Perm.SameCycle.trans ⟨k, hk⟩ hyz)
        · refine Or.inl ⟨m - k, ?_⟩
          have h1 := congrArg (basePairing d) hk
          rw [basePairing_zpow_cosetLoopPerm, basePairing_apply_apply] at h1
          rw [sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, h1, hm] }

private noncomputable def cosetOrbitFinset {d : ℕ} (σ : Equiv.Perm (Fin (2 * d)))
    (x : Fin (2 * d)) : Finset (Fin (2 * d)) := by
  classical
  exact Finset.univ.filter (fun y ↦ Equiv.Perm.SameCycle (cosetLoopPerm σ) x y)

private noncomputable def cosetClassFinset {d : ℕ} (σ : Equiv.Perm (Fin (2 * d)))
    (C : Quotient (cosetComponentSetoid σ)) : Finset (Fin (2 * d)) := by
  classical
  exact Finset.univ.filter (fun y ↦ Quotient.mk (cosetComponentSetoid σ) y = C)

private lemma cosetClassFinset_card_eq_two_mul {d : ℕ} (σ : Equiv.Perm (Fin (2 * d)))
    (x : Fin (2 * d)) :
    (cosetClassFinset σ (Quotient.mk (cosetComponentSetoid σ) x)).card =
      2 * (cosetOrbitFinset σ x).card := by
  classical
  have hunion : cosetClassFinset σ (Quotient.mk (cosetComponentSetoid σ) x) =
      cosetOrbitFinset σ x ∪ cosetOrbitFinset σ (basePairing d x) := by
    ext y
    simp only [cosetClassFinset, cosetOrbitFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Quotient.eq]
    exact ⟨fun h ↦ (cosetComponentSetoid σ).symm h, fun h ↦ (cosetComponentSetoid σ).symm h⟩
  have hdisj : Disjoint (cosetOrbitFinset σ x) (cosetOrbitFinset σ (basePairing d x)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [cosetOrbitFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    exact disjoint_sameCycle_basePairing σ x y ⟨hy1, hy2⟩
  have hcard_b : (cosetOrbitFinset σ (basePairing d x)).card = (cosetOrbitFinset σ x).card := by
    refine Finset.card_bij (fun y _ ↦ basePairing d y) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_)
      (fun y hy ↦ ?_)
    · simp only [cosetOrbitFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨k, hk⟩ := hy
      refine ⟨-k, ?_⟩
      have h1 := congrArg (basePairing d) hk
      rw [basePairing_zpow_cosetLoopPerm, basePairing_apply_apply] at h1
      exact h1
    · exact (basePairing d).injective h
    · simp only [cosetOrbitFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨k, hk⟩ := hy
      refine ⟨basePairing d y, ⟨-k, ?_⟩, basePairing_apply_apply d y⟩
      have h1 := congrArg (basePairing d) hk
      rw [basePairing_zpow_cosetLoopPerm] at h1
      exact h1
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_b]
  linarith

/-- The coset-type partition `pairCosetType σ : d.Partition` whose parts are the half-lengths of
the alternating cycles of `{2r, 2r+1}` and `{σ(2r), σ(2r+1)}` on `Fin (2 * d)`. -/
noncomputable def pairCosetType {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) : d.Partition := by
  classical
  let s := cosetComponentSetoid σ
  exact
    { parts := (Finset.univ : Finset (Quotient s)).val.map fun C ↦ (cosetClassFinset σ C).card / 2
      parts_pos := by
        intro m hm
        rw [Multiset.mem_map] at hm
        obtain ⟨C, _, rfl⟩ := hm
        induction C using Quotient.inductionOn' with
        | h x =>
          rw [cosetClassFinset_card_eq_two_mul, Nat.mul_div_cancel_left _ (by decide)]
          exact Finset.card_pos.mpr ⟨x, by simp [cosetOrbitFinset, Equiv.Perm.SameCycle.refl]⟩
      parts_sum := by
        have hsum2 : 2 * ((Finset.univ : Finset (Quotient s)).val.map
            fun C ↦ (cosetClassFinset σ C).card / 2).sum = 2 * d := by
          change 2 * ∑ C : Quotient s, (cosetClassFinset σ C).card / 2 = 2 * d
          rw [Finset.mul_sum]
          have hterm : ∀ C : Quotient s, 2 * ((cosetClassFinset σ C).card / 2) =
              (cosetClassFinset σ C).card := by
            intro C
            induction C using Quotient.inductionOn' with
            | h x => rw [cosetClassFinset_card_eq_two_mul, Nat.mul_div_cancel_left _ (by decide)]
          simp_rw [hterm]
          have hpart := Finset.card_eq_sum_card_fiberwise
            (f := fun y : Fin (2 * d) ↦ Quotient.mk s y) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)
          simpa [cosetClassFinset] using hpart.symm
        exact Nat.mul_left_cancel (by decide) hsum2 }

/-- The number of alternating cycles (connected components of the union of the two matchings)
associated to `σ : Equiv.Perm (Fin (2 * d))`. -/
noncomputable def cosetComponentCount {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) : ℕ :=
  (pairCosetType σ).parts.card

/-- Definitional expansion of `Weingarten.cosetComponentCount`. -/
theorem cosetComponentCount_def {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    cosetComponentCount σ = (pairCosetType σ).parts.card := by
  unfold cosetComponentCount
  rfl

/-- Twice `cosetComponentCount σ` equals the number of disjoint cycles of `cosetLoopPerm σ`. -/
theorem two_mul_cosetComponentCount {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    2 * cosetComponentCount σ =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (cosetLoopPerm σ))) := by
  classical
  have hconj : ∀ {u v : Fin (2 * d)}, Equiv.Perm.SameCycle (cosetLoopPerm σ) u v →
      Equiv.Perm.SameCycle (cosetLoopPerm σ) (basePairing d u) (basePairing d v) := by
    rintro u v ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h1 := congrArg (basePairing d) hk
    rw [basePairing_zpow_cosetLoopPerm] at h1
    exact h1
  let mapSC : Quotient (Equiv.Perm.SameCycle.setoid (cosetLoopPerm σ)) →
      Quotient (cosetComponentSetoid σ) :=
    Quotient.lift (fun x ↦ Quotient.mk (cosetComponentSetoid σ) x) fun _ _ hxy ↦
      Quotient.sound (Or.inl hxy)
  have hfib (C : Quotient (cosetComponentSetoid σ)) :
      (Finset.univ.filter fun q ↦ mapSC q = C).card = 2 := by
    induction C using Quotient.inductionOn' with
    | h x =>
      let q0 := Quotient.mk (Equiv.Perm.SameCycle.setoid (cosetLoopPerm σ)) x
      let q1 := Quotient.mk (Equiv.Perm.SameCycle.setoid (cosetLoopPerm σ)) (basePairing d x)
      have hne : q0 ≠ q1 := fun heq ↦ disjoint_sameCycle_basePairing σ x x
        ⟨Equiv.Perm.SameCycle.refl _ _, (Quotient.exact heq).symm⟩
      have hset : (Finset.univ.filter fun q ↦ mapSC q = Quotient.mk (cosetComponentSetoid σ) x) =
          {q0, q1} := by
        ext q
        induction q using Quotient.inductionOn' with
        | h y =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, mapSC, Quotient.lift_mk, q0, q1, Quotient.eq]
          change (cosetComponentSetoid σ).r y x ↔
            Equiv.Perm.SameCycle (cosetLoopPerm σ) y x ∨
              Equiv.Perm.SameCycle (cosetLoopPerm σ) y (basePairing d x)
          constructor <;> rintro (h | h)
          · exact Or.inl h
          · right; have hc := hconj h; rwa [basePairing_apply_apply] at hc
          · exact Or.inl h
          · right; have hc := hconj h; rwa [basePairing_apply_apply] at hc
      rw [hset, Finset.card_pair hne]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := mapSC) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hpart
  rw [cosetComponentCount_def, pairCosetType, Multiset.card_map, Finset.card_val,
    Nat.card_eq_fintype_card]
  simpa [Finset.card_univ, mul_comm] using hpart.symm

private lemma cosetLoopPerm_mul_mem_left {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup d) (τ : Equiv.Perm (Fin (2 * d))) :
    cosetLoopPerm (ζ * τ) = ζ * cosetLoopPerm τ * ζ⁻¹ := by
  have hcomm : ζ * basePairing d * ζ⁻¹ = basePairing d := by
    have hc := (mem_hyperoctahedralPairSubgroup_iff).mp hζ
    rw [← hc.eq, mul_inv_cancel_right]
  have hconj_b (y : Fin (2 * d)) : ζ (basePairing d (ζ⁻¹ y)) = basePairing d y := by
    simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun hcomm y
  have hconj_b_inv (y : Fin (2 * d)) : ζ⁻¹ (basePairing d y) = basePairing d (ζ⁻¹ y) := by
    rw [← hconj_b y, perm_inv_apply_self]
  ext x
  simp only [cosetLoopPerm, mul_inv_rev, Equiv.Perm.mul_apply, hconj_b_inv]

private lemma cosetLoopPerm_mul_mem_right {d : ℕ} (τ : Equiv.Perm (Fin (2 * d)))
    {ζ : Equiv.Perm (Fin (2 * d))} (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    cosetLoopPerm (τ * ζ) = cosetLoopPerm τ := by
  have hcomm : ζ * basePairing d * ζ⁻¹ = basePairing d := by
    have hc := (mem_hyperoctahedralPairSubgroup_iff).mp hζ
    rw [← hc.eq, mul_inv_cancel_right]
  ext x
  simp only [cosetLoopPerm, mul_inv_rev, Equiv.Perm.mul_apply]
  have h1 : (ζ * basePairing d * ζ⁻¹) (τ⁻¹ (basePairing d x)) =
      basePairing d (τ⁻¹ (basePairing d x)) := by rw [hcomm]
  simp only [Equiv.Perm.mul_apply] at h1
  rw [h1]

private lemma perm_zpow_natMod_of_pow_eq_self {α : Type*} (w : Equiv.Perm α) (x : α)
    {k : ℕ} (hkpos : 0 < k) (hwk : (w ^ k) x = x) (n : ℤ) :
    (w ^ n) x = (w ^ (n.natMod k)) x := by
  have hdiv : n = (k : ℤ) * (n / k) + (n.natMod k : ℤ) := by
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg n (by omega)), Int.mul_ediv_add_emod]
  have hpow_mul : ∀ q : ℤ, (w ^ ((k : ℤ) * q)) x = x := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
      have : (k : ℤ) * (q + 1) = (k : ℤ) + (k : ℤ) * q := by ring
      rw [this, zpow_add, Equiv.Perm.mul_apply, ih, zpow_natCast, hwk]
    | pred q ih =>
      have hexp : (k : ℤ) * (-(q : ℤ) - 1) = -(k : ℤ) + (k : ℤ) * -(q : ℤ) := by ring
      have hstep : (w ^ ((k : ℤ) * (-(q : ℤ) - 1))) x =
          (w ^ (-(k : ℤ))) ((w ^ ((k : ℤ) * -(q : ℤ))) x) := by
        rw [hexp, zpow_add, Equiv.Perm.mul_apply]
      rw [hstep, ih, zpow_neg, zpow_natCast]
      conv_lhs => arg 2; rw [← hwk]
      exact perm_inv_apply_self (w ^ k) x
  conv_lhs => rw [hdiv]
  rw [add_comm, zpow_add, Equiv.Perm.mul_apply, hpow_mul, zpow_natCast]

private lemma card_orbit_le_of_pow_eq_self {α : Type*} [Fintype α] [DecidableEq α]
    (w : Equiv.Perm α) (x : α) {k : ℕ} (hkpos : 0 < k) (hwk : (w ^ k) x = x) :
    (Finset.univ.filter (fun y ↦ Equiv.Perm.SameCycle w x y)).card ≤ k := by
  have hsub : Finset.univ.filter (fun y ↦ Equiv.Perm.SameCycle w x y) ⊆
      (Finset.range k).image (fun j ↦ (w ^ j) x) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨n, rfl⟩ := hy
    rw [Finset.mem_image]
    refine ⟨n.natMod k, Finset.mem_range.mpr ?_,
      (perm_zpow_natMod_of_pow_eq_self w x hkpos hwk n).symm⟩
    rw [Int.natMod]
    have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < k)
    have := Int.emod_nonneg n (by omega : (k : ℤ) ≠ 0); omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma perm_pow_sub_eq_self {α : Type*} (w : Equiv.Perm α) (x : α)
    {a b : ℕ} (hab : a ≤ b) (heq : (w ^ a) x = (w ^ b) x) :
    (w ^ (b - a)) x = x := by
  have h1 := congrArg (w ^ (-(a : ℤ))) heq
  have hexp : -(a : ℤ) + (b : ℤ) = ((b - a : ℕ) : ℤ) := by omega
  have h2 : (w ^ (-(a : ℤ))) ((w ^ b) x) = (w ^ ((b - a : ℕ) : ℤ)) x := by
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, hexp]
  have h3 : (w ^ (-(a : ℤ))) ((w ^ a) x) = x := by
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.coe_one, id_eq]
  rw [← zpow_natCast, ← h2, ← h1, h3]

private lemma orbit_zpow_period {α : Type*} [Fintype α] [DecidableEq α]
    (w : Equiv.Perm α) (x : α) :
    let L := (Finset.univ.filter (fun y ↦ Equiv.Perm.SameCycle w x y)).card
    0 < L ∧ (w ^ L) x = x ∧
      ∀ (m₁ m₂ : ℕ), m₁ < L → m₂ < L → (w ^ m₁) x = (w ^ m₂) x → m₁ = m₂ := by
  intro L
  have hLpos : 0 < L := Finset.card_pos.mpr ⟨x, by simp [Equiv.Perm.SameCycle.refl]⟩
  have hex : ∃ (m₁ m₂ : Fin (L + 1)), m₁ ≠ m₂ ∧ (w ^ (m₁ : ℕ)) x = (w ^ (m₂ : ℕ)) x := by
    obtain ⟨m₁, m₂, hne, heq_sub⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (f := fun m : Fin (L + 1) ↦
        (⟨(w ^ (m : ℕ)) x, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨(m : ℤ), by simp [zpow_natCast]⟩⟩⟩ :
          {y // y ∈ Finset.univ.filter (fun y ↦ Equiv.Perm.SameCycle w x y)}))
      (by simp only [Fintype.card_coe, Fintype.card_fin, L, Nat.lt_succ_self])
    exact ⟨m₁, m₂, hne, congrArg Subtype.val heq_sub⟩
  obtain ⟨m₁, m₂, hne, heq⟩ := hex
  have hper_ex : ∃ k : ℕ, 0 < k ∧ k ≤ L ∧ (w ^ k) x = x := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
    · exact ⟨m₂ - m₁, by omega, by omega, perm_pow_sub_eq_self w x (by omega) heq⟩
    · exact ⟨m₁ - m₂, by omega, by omega, perm_pow_sub_eq_self w x (by omega) heq.symm⟩
  obtain ⟨k, hkpos, hkle, hwk⟩ := hper_ex
  have hkL : k = L := le_antisymm hkle (card_orbit_le_of_pow_eq_self w x hkpos hwk)
  subst hkL; refine ⟨hLpos, hwk, fun a b ha hb hab ↦ ?_⟩; by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt' | hgt'
  · have := card_orbit_le_of_pow_eq_self w x (by omega : 0 < b - a)
      (perm_pow_sub_eq_self w x (by omega) hab); omega
  · have := card_orbit_le_of_pow_eq_self w x (by omega : 0 < a - b)
      (perm_pow_sub_eq_self w x (by omega) hab.symm); omega

private lemma exists_bij_of_multiset_map_eq {α β γ : Type*} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ)
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ e : α ≃ β, ∀ a : α, g (e a) = f a := by
  classical
  have hfiber (c : γ) :
      (Finset.univ.filter (fun a ↦ f a = c)).card =
        (Finset.univ.filter (fun b ↦ g b = c)).card := by
    have hc := congrArg (Multiset.count c) h
    simp only [Multiset.count_map, Finset.card_def, Finset.filter_val] at hc ⊢
    simpa [eq_comm] using hc
  have hbij (c : γ) : ∃ ec : {a // f a = c} ≃ {b // g b = c}, True :=
    ⟨Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hfiber c]), trivial⟩
  choose ec _ using hbij
  refine ⟨
    { toFun := fun a ↦ (ec (f a) ⟨a, rfl⟩).1
      invFun := fun b ↦ ((ec (g b)).symm ⟨b, rfl⟩).1
      left_inv := fun a ↦ by
        dsimp only
        have h1 : g (ec (f a) ⟨a, rfl⟩).1 = f a := (ec (f a) ⟨a, rfl⟩).2
        have h2 : (⟨(ec (f a) ⟨a, rfl⟩).1, h1⟩ : {b // g b = f a}) = ec (f a) ⟨a, rfl⟩ :=
          Subtype.ext rfl
        have h3 : ∀ (c : γ) (hc : f a = c) (y : {b // g b = c}),
            ((ec c).symm y).1 = ((ec (f a)).symm ⟨y.1, y.2.trans hc.symm⟩).1 := by
          rintro _ rfl y; rfl
        rw [h3 (g (ec (f a) ⟨a, rfl⟩).1) h1.symm ⟨(ec (f a) ⟨a, rfl⟩).1, rfl⟩, h2,
          (ec (f a)).symm_apply_apply]
      right_inv := fun b ↦ by
        dsimp only
        have h1 : f ((ec (g b)).symm ⟨b, rfl⟩).1 = g b := ((ec (g b)).symm ⟨b, rfl⟩).2
        have h2 : (⟨((ec (g b)).symm ⟨b, rfl⟩).1, h1⟩ : {a // f a = g b}) =
            (ec (g b)).symm ⟨b, rfl⟩ := Subtype.ext rfl
        have h3 : ∀ (c : γ) (hc : g b = c) (x : {a // f a = c}),
            (ec c x).1 = (ec (g b) ⟨x.1, x.2.trans hc.symm⟩).1 := by
          rintro _ rfl x; rfl
        rw [h3 (f ((ec (g b)).symm ⟨b, rfl⟩).1) h1.symm ⟨((ec (g b)).symm ⟨b, rfl⟩).1, rfl⟩, h2,
          (ec (g b)).apply_symm_apply] },
    fun a ↦ (ec (f a) ⟨a, rfl⟩).2⟩

/-- **Double-coset classification**: two permutations `σ, τ : Equiv.Perm (Fin (2 * d))` induce the
same coset-type partition if and only if they belong to the same double coset
`hyperoctahedralPairSubgroup d * {τ} * hyperoctahedralPairSubgroup d`. -/
theorem pairCosetType_eq_iff_mem_doubleCoset {d : ℕ} (σ τ : Equiv.Perm (Fin (2 * d))) :
    pairCosetType σ = pairCosetType τ ↔
      σ ∈ DoubleCoset.doubleCoset τ (hyperoctahedralPairSubgroup d)
        (hyperoctahedralPairSubgroup d) := by
  classical
  constructor
  · intro heq
    have hmap : (Finset.univ : Finset (Quotient (cosetComponentSetoid σ))).val.map
          (fun C ↦ (cosetClassFinset σ C).card / 2) =
        (Finset.univ : Finset (Quotient (cosetComponentSetoid τ))).val.map
          (fun C ↦ (cosetClassFinset τ C).card / 2) := congrArg Nat.Partition.parts heq
    obtain ⟨eC, heC⟩ := exists_bij_of_multiset_map_eq _ _ hmap
    let xC (C : Quotient (cosetComponentSetoid σ)) : Fin (2 * d) := Quotient.out C
    let yC (C : Quotient (cosetComponentSetoid σ)) : Fin (2 * d) := Quotient.out (eC C)
    have hL (C : Quotient (cosetComponentSetoid σ)) :
        (cosetOrbitFinset σ (xC C)).card = (cosetOrbitFinset τ (yC C)).card := by
      have h1 := heC C
      have hx : Quotient.mk (cosetComponentSetoid σ) (xC C) = C := Quotient.out_eq C
      have hy : Quotient.mk (cosetComponentSetoid τ) (yC C) = eC C := Quotient.out_eq (eC C)
      have hσC : (cosetClassFinset σ C).card / 2 = (cosetOrbitFinset σ (xC C)).card := by
        have h' := cosetClassFinset_card_eq_two_mul σ (xC C); rw [hx] at h'; omega
      have hτC : (cosetClassFinset τ (eC C)).card / 2 = (cosetOrbitFinset τ (yC C)).card := by
        have h' := cosetClassFinset_card_eq_two_mul τ (yC C); rw [hy] at h'; omega
      rw [hσC, hτC] at h1; exact h1.symm
    let L (C : Quotient (cosetComponentSetoid σ)) : ℕ := (cosetOrbitFinset σ (xC C)).card
    have hspec (z : Fin (2 * d)) :
        ∃ (m : Fin (L (Quotient.mk (cosetComponentSetoid σ) z))) (b : Bool),
          z = if b then basePairing d
                ((cosetLoopPerm σ ^ (m : ℕ)) (xC (Quotient.mk (cosetComponentSetoid σ) z)))
              else (cosetLoopPerm σ ^ (m : ℕ)) (xC (Quotient.mk (cosetComponentSetoid σ) z)) := by
      set C := Quotient.mk (cosetComponentSetoid σ) z
      have hrel : (cosetComponentSetoid σ).r (xC C) z := Quotient.exact (Quotient.out_eq C)
      obtain ⟨hLpos, hper, _⟩ := orbit_zpow_period (cosetLoopPerm σ) (xC C)
      have hLposC : 0 < L C := hLpos
      have hpow_z (n : ℤ) : ((cosetLoopPerm σ) ^ n) (xC C) =
          ((cosetLoopPerm σ) ^ (n.natMod (L C))) (xC C) :=
        perm_zpow_natMod_of_pow_eq_self (cosetLoopPerm σ) (xC C) hLpos hper n
      have hm_lt (n : ℤ) : n.natMod (L C) < L C := by
        rw [Int.natMod]
        have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < L C)
        have := Int.emod_nonneg n (by omega : (L C : ℤ) ≠ 0); omega
      rcases hrel with ⟨n, hn⟩ | ⟨n, hn⟩
      · refine ⟨⟨n.natMod (L C), hm_lt n⟩, false, ?_⟩; simp [← hpow_z n, hn]
      · refine ⟨⟨(-n).natMod (L C), hm_lt (-n)⟩, true, ?_⟩
        have hb : basePairing d z = ((cosetLoopPerm σ) ^ (-n)) (xC C) := by
          have h1 := congrArg (basePairing d) hn
          rw [basePairing_zpow_cosetLoopPerm, basePairing_apply_apply] at h1; exact h1.symm
        have hbz := congrArg (basePairing d) hb
        rw [basePairing_apply_apply, hpow_z (-n)] at hbz; exact hbz
    let fwd (z : Fin (2 * d)) : Fin (2 * d) :=
      let C := Quotient.mk (cosetComponentSetoid σ) z
      let m := Classical.choose (hspec z)
      let b := Classical.choose (Classical.choose_spec (hspec z))
      if b then basePairing d ((cosetLoopPerm τ ^ (m : ℕ)) (yC C))
      else (cosetLoopPerm τ ^ (m : ℕ)) (yC C)
    have hfwd_formula (C : Quotient (cosetComponentSetoid σ)) (m : Fin (L C)) (b : Bool) :
        fwd (if b then basePairing d ((cosetLoopPerm σ ^ (m : ℕ)) (xC C))
             else (cosetLoopPerm σ ^ (m : ℕ)) (xC C)) =
          if b then basePairing d ((cosetLoopPerm τ ^ (m : ℕ)) (yC C))
          else (cosetLoopPerm τ ^ (m : ℕ)) (yC C) := by
      set z := if b then basePairing d ((cosetLoopPerm σ ^ (m : ℕ)) (xC C))
               else (cosetLoopPerm σ ^ (m : ℕ)) (xC C)
      have hCz : Quotient.mk (cosetComponentSetoid σ) z = C := by
        rw [← Quotient.out_eq C]
        apply Quotient.sound
        change (cosetComponentSetoid σ).r z (xC C)
        cases b
        · simp only [z, Bool.false_eq_true, ↓reduceIte]
          exact Or.inl ⟨-(m : ℤ), by simp [zpow_neg, zpow_natCast, perm_inv_apply_self]⟩
        · refine Or.inr ⟨-(m : ℤ), ?_⟩
          simp only [z, ↓reduceIte, basePairing_apply_apply, zpow_neg, zpow_natCast,
            perm_inv_apply_self]
      dsimp only [fwd]
      have hraw := Classical.choose_spec (Classical.choose_spec (hspec z))
      set m' := Classical.choose (hspec z)
      set b' := Classical.choose (Classical.choose_spec (hspec z))
      have hz_eq : z = if b'
          then basePairing d ((cosetLoopPerm σ ^ (m' : ℕ)) (xC C))
          else (cosetLoopPerm σ ^ (m' : ℕ)) (xC C) := by
        change z = if b'
          then basePairing d
            ((cosetLoopPerm σ ^ (m' : ℕ)) (xC (Quotient.mk (cosetComponentSetoid σ) z)))
          else (cosetLoopPerm σ ^ (m' : ℕ)) (xC (Quotient.mk (cosetComponentSetoid σ) z)) at hraw
        simpa [hCz] using hraw
      change (if b' then basePairing d ((cosetLoopPerm τ ^ (m' : ℕ)) (yC _))
              else (cosetLoopPerm τ ^ (m' : ℕ)) (yC _)) = _
      have hb_eq : b' = b := by
        by_contra hne
        cases b <;> cases hb' : b' <;> simp [hb'] at hne
        · dsimp only [z] at hz_eq
          rw [hb'] at hz_eq
          simp only [Bool.false_eq_true, ↓reduceIte] at hz_eq
          have h2 := basePairing_zpow_cosetLoopPerm σ (m : ℕ) (xC C)
          rw [zpow_natCast, hz_eq, basePairing_apply_apply] at h2
          exact disjoint_sameCycle_basePairing σ (xC C) ((cosetLoopPerm σ ^ (m' : ℕ)) (xC C))
            ⟨⟨(m' : ℕ), by rw [zpow_natCast]⟩, ⟨-(m : ℤ), h2.symm⟩⟩
        · dsimp only [z] at hz_eq
          rw [hb'] at hz_eq
          simp only [Bool.false_eq_true, ↓reduceIte] at hz_eq
          have h2 := basePairing_zpow_cosetLoopPerm σ (m' : ℕ) (xC C)
          rw [zpow_natCast, ← hz_eq, basePairing_apply_apply] at h2
          exact disjoint_sameCycle_basePairing σ (xC C) ((cosetLoopPerm σ ^ (m : ℕ)) (xC C))
            ⟨⟨(m : ℕ), by rw [zpow_natCast]⟩, ⟨-(m' : ℤ), h2.symm⟩⟩
      have hm_eq : (m' : ℕ) = (m : ℕ) := by
        have hinj := (orbit_zpow_period (cosetLoopPerm σ) (xC C)).2.2
        have h1 : ((cosetLoopPerm σ) ^ (m' : ℕ)) (xC C) = ((cosetLoopPerm σ) ^ (m : ℕ)) (xC C) := by
          cases b
          · dsimp only [z] at hz_eq
            simp only [hb_eq, Bool.false_eq_true, ↓reduceIte] at hz_eq
            exact hz_eq.symm
          · dsimp only [z] at hz_eq
            simp only [hb_eq, ↓reduceIte] at hz_eq
            exact (basePairing d).injective hz_eq.symm
        have hm'lt : (m' : ℕ) < L C := by simpa [hCz] using m'.2
        exact hinj _ _ hm'lt m.2 h1
      simp only [hCz, hb_eq, hm_eq]
    have hfwd_inj : Function.Injective fwd := by
      intro z₁ z₂ h
      set C₁ := Quotient.mk (cosetComponentSetoid σ) z₁
      set C₂ := Quotient.mk (cosetComponentSetoid σ) z₂
      obtain ⟨m₁, b₁, hz₁⟩ := hspec z₁
      obtain ⟨m₂, b₂, hz₂⟩ := hspec z₂
      change z₁ = if b₁ then basePairing d ((cosetLoopPerm σ ^ (m₁ : ℕ)) (xC C₁))
                  else (cosetLoopPerm σ ^ (m₁ : ℕ)) (xC C₁) at hz₁
      change z₂ = if b₂ then basePairing d ((cosetLoopPerm σ ^ (m₂ : ℕ)) (xC C₂))
                  else (cosetLoopPerm σ ^ (m₂ : ℕ)) (xC C₂) at hz₂
      rw [hz₁, hz₂] at h
      rw [hfwd_formula C₁ m₁ b₁, hfwd_formula C₂ m₂ b₂] at h
      have hC12 : C₁ = C₂ := by
        apply eC.injective
        rw [← Quotient.out_eq (eC C₁), ← Quotient.out_eq (eC C₂)]
        apply Quotient.sound
        have hr1 : (cosetComponentSetoid τ).r (yC C₁)
            (if b₁ then basePairing d ((cosetLoopPerm τ ^ (m₁ : ℕ)) (yC C₁))
             else (cosetLoopPerm τ ^ (m₁ : ℕ)) (yC C₁)) := by
          cases b₁
          · exact Or.inl ⟨(m₁ : ℕ), by simp [zpow_natCast]⟩
          · refine Or.inr ⟨-(m₁ : ℤ), ?_⟩
            have := basePairing_zpow_cosetLoopPerm τ (m₁ : ℕ) (yC C₁)
            simpa using this.symm
        have hr2 : (cosetComponentSetoid τ).r (yC C₂)
            (if b₂ then basePairing d ((cosetLoopPerm τ ^ (m₂ : ℕ)) (yC C₂))
             else (cosetLoopPerm τ ^ (m₂ : ℕ)) (yC C₂)) := by
          cases b₂
          · exact Or.inl ⟨(m₂ : ℕ), by simp [zpow_natCast]⟩
          · refine Or.inr ⟨-(m₂ : ℤ), ?_⟩
            have := basePairing_zpow_cosetLoopPerm τ (m₂ : ℕ) (yC C₂)
            simpa using this.symm
        rw [h] at hr1
        exact (cosetComponentSetoid τ).trans hr1 ((cosetComponentSetoid τ).symm hr2)
      have hyC : yC C₁ = yC C₂ := congrArg yC hC12
      have hxC : xC C₁ = xC C₂ := congrArg xC hC12
      have hLC : L C₁ = L C₂ := congrArg L hC12
      rw [← hyC] at h
      have hb12 : b₁ = b₂ := by
        by_contra hne
        cases b₁ <;> cases b₂ <;> simp at hne
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have h2 := basePairing_zpow_cosetLoopPerm τ (m₂ : ℕ) (yC C₁)
          rw [zpow_natCast, ← h] at h2
          exact disjoint_sameCycle_basePairing τ (yC C₁) ((cosetLoopPerm τ ^ (m₁ : ℕ)) (yC C₁))
            ⟨⟨(m₁ : ℕ), by rw [zpow_natCast]⟩, ⟨-(m₂ : ℤ), h2.symm⟩⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have h2 := basePairing_zpow_cosetLoopPerm τ (m₁ : ℕ) (yC C₁)
          rw [zpow_natCast, h] at h2
          exact disjoint_sameCycle_basePairing τ (yC C₁) ((cosetLoopPerm τ ^ (m₂ : ℕ)) (yC C₁))
            ⟨⟨(m₂ : ℕ), by rw [zpow_natCast]⟩, ⟨-(m₁ : ℤ), h2.symm⟩⟩
      subst hb12
      have hm12 : (m₁ : ℕ) = (m₂ : ℕ) := by
        have hinj := (orbit_zpow_period (cosetLoopPerm τ) (yC C₁)).2.2
        have hm1' : (m₁ : ℕ) < (cosetOrbitFinset τ (yC C₁)).card := by rw [← hL]; exact m₁.2
        have hm2' : (m₂ : ℕ) < (cosetOrbitFinset τ (yC C₁)).card := by
          rw [← hL]; change (m₂ : ℕ) < L C₁; rw [hLC]; exact m₂.2
        cases b₁
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact hinj _ _ hm1' hm2' h
        · simp only [↓reduceIte] at h
          exact hinj _ _ hm1' hm2' ((basePairing d).injective h)
      rw [hz₁, hz₂, ← hxC, hm12]
    let ζ₁ : Equiv.Perm (Fin (2 * d)) :=
      Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)
    have hζ₁_b0 : ζ₁ * basePairing d = basePairing d * ζ₁ := by
      ext z
      set C := Quotient.mk (cosetComponentSetoid σ) z
      obtain ⟨m, b, hz⟩ := hspec z
      change z = if b then basePairing d ((cosetLoopPerm σ ^ (m : ℕ)) (xC C))
                 else (cosetLoopPerm σ ^ (m : ℕ)) (xC C) at hz
      rw [hz]
      simp only [Equiv.Perm.mul_apply, ζ₁, Equiv.ofBijective_apply]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have htrue := hfwd_formula C m true
        have hfalse := hfwd_formula C m false
        simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
        rw [htrue, hfalse]
      · simp only [↓reduceIte, basePairing_apply_apply]
        have htrue := hfwd_formula C m true
        have hfalse := hfwd_formula C m false
        simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
        rw [htrue, hfalse, basePairing_apply_apply]
    have hζ₁_mem : ζ₁ ∈ hyperoctahedralPairSubgroup d :=
      (mem_hyperoctahedralPairSubgroup_iff).mpr hζ₁_b0.symm
    have hζ₁_w : ζ₁ * cosetLoopPerm σ = cosetLoopPerm τ * ζ₁ := by
      ext z
      set C := Quotient.mk (cosetComponentSetoid σ) z
      obtain ⟨m, b, hz⟩ := hspec z
      change z = if b then basePairing d ((cosetLoopPerm σ ^ (m : ℕ)) (xC C))
                 else (cosetLoopPerm σ ^ (m : ℕ)) (xC C) at hz
      rw [hz]
      simp only [Equiv.Perm.mul_apply, ζ₁, Equiv.ofBijective_apply]
      have hsucc (k : ℕ) (hk : k < L C) :
          fwd ((cosetLoopPerm σ ^ (k + 1)) (xC C)) =
            (cosetLoopPerm τ ^ (k + 1)) (yC C) := by
        by_cases hlt : k + 1 < L C
        · exact hfwd_formula C ⟨k + 1, hlt⟩ false
        · have heqL : k + 1 = L C := by omega
          have hperσ : (cosetLoopPerm σ ^ L C) (xC C) = xC C :=
            (orbit_zpow_period (cosetLoopPerm σ) (xC C)).2.1
          have hLτ : L C = (cosetOrbitFinset τ (yC C)).card := hL C
          have hyL : (cosetLoopPerm τ ^ L C) (yC C) = yC C := by
            rw [hLτ]; exact (orbit_zpow_period (cosetLoopPerm τ) (yC C)).2.1
          rw [heqL, hperσ, hyL]
          have h0 := hfwd_formula C ⟨0, (orbit_zpow_period (cosetLoopPerm σ) (xC C)).1⟩ false
          simpa using h0
      have hpred (k : ℕ) (hk : k < L C) :
          fwd ((cosetLoopPerm σ)⁻¹ ((cosetLoopPerm σ ^ k) (xC C))) =
            (cosetLoopPerm τ)⁻¹ ((cosetLoopPerm τ ^ k) (yC C)) := by
        cases k with
        | zero =>
          simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
          have hLposC : 0 < L C := (orbit_zpow_period (cosetLoopPerm σ) (xC C)).1
          have hperσ : (cosetLoopPerm σ ^ L C) (xC C) = xC C :=
            (orbit_zpow_period (cosetLoopPerm σ) (xC C)).2.1
          have hLτ : L C = (cosetOrbitFinset τ (yC C)).card := hL C
          have hperτ : (cosetLoopPerm τ ^ L C) (yC C) = yC C := by
            rw [hLτ]; exact (orbit_zpow_period (cosetLoopPerm τ) (yC C)).2.1
          have h1 : (cosetLoopPerm σ)⁻¹ (xC C) = (cosetLoopPerm σ ^ (L C - 1)) (xC C) := by
            apply (cosetLoopPerm σ).injective
            rw [perm_apply_inv_self, ← Equiv.Perm.mul_apply, ← pow_succ',
              Nat.sub_add_cancel hLposC, hperσ]
          have h2 : (cosetLoopPerm τ)⁻¹ (yC C) = (cosetLoopPerm τ ^ (L C - 1)) (yC C) := by
            apply (cosetLoopPerm τ).injective
            rw [perm_apply_inv_self, ← Equiv.Perm.mul_apply, ← pow_succ',
              Nat.sub_add_cancel hLposC, hperτ]
          rw [h1, h2]
          exact hfwd_formula C ⟨L C - 1, by omega⟩ false
        | succ k' =>
          have h1 : (cosetLoopPerm σ)⁻¹ ((cosetLoopPerm σ ^ (k' + 1)) (xC C)) =
              (cosetLoopPerm σ ^ k') (xC C) := by
            rw [pow_succ', Equiv.Perm.mul_apply, perm_inv_apply_self]
          have h2 : (cosetLoopPerm τ)⁻¹ ((cosetLoopPerm τ ^ (k' + 1)) (yC C)) =
              (cosetLoopPerm τ ^ k') (yC C) := by
            rw [pow_succ', Equiv.Perm.mul_apply, perm_inv_apply_self]
          rw [h1, h2]
          exact hfwd_formula C ⟨k', by omega⟩ false
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hf0 := hfwd_formula C m false
        simp only [Bool.false_eq_true, ↓reduceIte] at hf0
        rw [hf0, ← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.mul_apply, ← pow_succ']
        exact congrArg Fin.val (hsucc m m.2)
      · simp only [↓reduceIte]
        have hf1 := hfwd_formula C m true
        simp only [↓reduceIte] at hf1
        have hstepσ : cosetLoopPerm σ (basePairing d ((cosetLoopPerm σ ^ (m : ℕ)) (xC C))) =
            basePairing d ((cosetLoopPerm σ)⁻¹ ((cosetLoopPerm σ ^ (m : ℕ)) (xC C))) := by
          have h1 := Equiv.Perm.congr_fun (basePairing_semiconjBy_cosetLoopPerm σ).eq
            ((cosetLoopPerm σ)⁻¹ ((cosetLoopPerm σ ^ (m : ℕ)) (xC C)))
          simp only [Equiv.Perm.mul_apply, perm_apply_inv_self] at h1
          have h2 := congrArg (cosetLoopPerm σ) h1
          simpa [perm_apply_inv_self] using h2
        have hstepτ : cosetLoopPerm τ (basePairing d ((cosetLoopPerm τ ^ (m : ℕ)) (yC C))) =
            basePairing d ((cosetLoopPerm τ)⁻¹ ((cosetLoopPerm τ ^ (m : ℕ)) (yC C))) := by
          have h1 := Equiv.Perm.congr_fun (basePairing_semiconjBy_cosetLoopPerm τ).eq
            ((cosetLoopPerm τ)⁻¹ ((cosetLoopPerm τ ^ (m : ℕ)) (yC C)))
          simp only [Equiv.Perm.mul_apply, perm_apply_inv_self] at h1
          have h2 := congrArg (cosetLoopPerm τ) h1
          simpa [perm_apply_inv_self] using h2
        rw [hf1, hstepσ, hstepτ]
        have hb_comm := Equiv.Perm.congr_fun hζ₁_b0
          ((cosetLoopPerm σ)⁻¹ ((cosetLoopPerm σ ^ (m : ℕ)) (xC C)))
        simp only [Equiv.Perm.mul_apply, ζ₁, Equiv.ofBijective_apply] at hb_comm
        rw [hb_comm, hpred m m.2]
    have hconj_b : ζ₁ * (σ * basePairing d * σ⁻¹) * ζ₁⁻¹ = τ * basePairing d * τ⁻¹ := by
      have h1 :
          ζ₁ * (cosetLoopPerm σ * basePairing d) = (cosetLoopPerm τ * basePairing d) * ζ₁ := by
        calc
          ζ₁ * (cosetLoopPerm σ * basePairing d)
            = (ζ₁ * cosetLoopPerm σ) * basePairing d := by rw [mul_assoc]
          _ = (cosetLoopPerm τ * ζ₁) * basePairing d := by rw [hζ₁_w]
          _ = cosetLoopPerm τ * (ζ₁ * basePairing d) := by rw [mul_assoc]
          _ = cosetLoopPerm τ * (basePairing d * ζ₁) := by rw [hζ₁_b0]
          _ = (cosetLoopPerm τ * basePairing d) * ζ₁ := by rw [mul_assoc]
      have h2 : cosetLoopPerm σ * basePairing d = σ * basePairing d * σ⁻¹ := by
        simp [cosetLoopPerm, mul_assoc]
      have h3 : cosetLoopPerm τ * basePairing d = τ * basePairing d * τ⁻¹ := by
        simp [cosetLoopPerm, mul_assoc]
      rw [h2, h3] at h1
      rw [h1, mul_inv_cancel_right]
    set ζ₂ : Equiv.Perm (Fin (2 * d)) := τ⁻¹ * ζ₁ * σ
    have hζ₂_mem : ζ₂ ∈ hyperoctahedralPairSubgroup d := by
      rw [mem_hyperoctahedralPairSubgroup_iff]
      have h1 := congrArg (fun p ↦ τ⁻¹ * p * τ) hconj_b
      have h2 : τ⁻¹ * (τ * basePairing d * τ⁻¹) * τ = basePairing d := by simp [mul_assoc]
      have h3 : τ⁻¹ * (ζ₁ * (σ * basePairing d * σ⁻¹) * ζ₁⁻¹) * τ =
          ζ₂ * basePairing d * ζ₂⁻¹ := by
        simp only [ζ₂, mul_inv_rev, inv_inv, mul_assoc]
      rw [h2, h3] at h1
      simpa [Commute, SemiconjBy, mul_assoc] using congrArg (· * ζ₂) h1.symm
    rw [DoubleCoset.mem_doubleCoset]
    refine ⟨ζ₁⁻¹, inv_mem hζ₁_mem, ζ₂, hζ₂_mem, ?_⟩
    simp [ζ₂, mul_assoc]
  · intro hmem
    rw [DoubleCoset.mem_doubleCoset] at hmem
    obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, rfl⟩ := hmem
    have hloop : cosetLoopPerm (ζ₁ * τ * ζ₂) = ζ₁ * cosetLoopPerm τ * ζ₁⁻¹ := by
      rw [cosetLoopPerm_mul_mem_right _ hζ₂, cosetLoopPerm_mul_mem_left hζ₁]
    have hb0 : ζ₁ * basePairing d = basePairing d * ζ₁ :=
      ((mem_hyperoctahedralPairSubgroup_iff).mp hζ₁).symm.eq
    have hb_inv (u : Fin (2 * d)) : basePairing d (ζ₁⁻¹ u) = ζ₁⁻¹ (basePairing d u) := by
      apply ζ₁.injective
      have h1 := Equiv.Perm.congr_fun hb0 (ζ₁⁻¹ u)
      simp only [Equiv.Perm.mul_apply, perm_apply_inv_self] at h1
      rw [perm_apply_inv_self]
      exact h1
    have hsemi : SemiconjBy ζ₁ (cosetLoopPerm τ) (ζ₁ * cosetLoopPerm τ * ζ₁⁻¹) := by
      simp [SemiconjBy, mul_assoc]
    have hconj_zpow (k : ℤ) (u : Fin (2 * d)) :
        ((ζ₁ * cosetLoopPerm τ * ζ₁⁻¹) ^ k) (ζ₁ u) = ζ₁ ((cosetLoopPerm τ ^ k) u) := by
      have h1 := Equiv.Perm.congr_fun (hsemi.zpow_right k) u
      simp only [Equiv.Perm.mul_apply] at h1
      exact h1.symm
    have hrel_iff (x y : Fin (2 * d)) :
        (cosetComponentSetoid (ζ₁ * τ * ζ₂)).r x y ↔
          (cosetComponentSetoid τ).r (ζ₁⁻¹ x) (ζ₁⁻¹ y) := by
      constructor
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · refine Or.inl ⟨k, ?_⟩
          have hk' : ((ζ₁ * cosetLoopPerm τ * ζ₁⁻¹) ^ k) (ζ₁ (ζ₁⁻¹ x)) = y := by
            simpa [hloop, perm_apply_inv_self] using hk
          rw [hconj_zpow] at hk'; exact ζ₁.injective (hk'.trans (perm_apply_inv_self ζ₁ y).symm)
        · refine Or.inr ⟨k, ?_⟩
          have hk' : ((ζ₁ * cosetLoopPerm τ * ζ₁⁻¹) ^ k) (ζ₁ (ζ₁⁻¹ (basePairing d x))) = y := by
            simpa [hloop, perm_apply_inv_self] using hk
          rw [hconj_zpow, ← hb_inv] at hk'
          exact ζ₁.injective (hk'.trans (perm_apply_inv_self ζ₁ y).symm)
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · refine Or.inl ⟨k, ?_⟩
          have h1 := congrArg ζ₁ hk
          rwa [← hconj_zpow, perm_apply_inv_self, perm_apply_inv_self, ← hloop] at h1
        · refine Or.inr ⟨k, ?_⟩
          rw [hb_inv] at hk
          have h1 := congrArg ζ₁ hk
          rwa [← hconj_zpow, perm_apply_inv_self, perm_apply_inv_self, ← hloop] at h1
    ext : 1
    simp only [pairCosetType]
    refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _)
      (fun C _ ↦ Quotient.liftOn' C (fun x ↦ Quotient.mk (cosetComponentSetoid τ) (ζ₁⁻¹ x))
        fun x y hxy ↦ Quotient.sound ((hrel_iff x y).mp hxy))
      (fun C _ ↦ Finset.mem_val.mpr (Finset.mem_univ _))
      (fun C₁ _ C₂ _ h ↦ by
        induction C₁ using Quotient.inductionOn' with
        | h x₁ =>
          induction C₂ using Quotient.inductionOn' with
          | h x₂ => exact Quotient.sound ((hrel_iff x₁ x₂).mpr (Quotient.exact h)))
      (fun D _ ↦ by
        induction D using Quotient.inductionOn' with
        | h y => exact ⟨Quotient.mk (cosetComponentSetoid (ζ₁ * τ * ζ₂)) (ζ₁ y),
            Finset.mem_val.mpr (Finset.mem_univ _), by simp⟩)
      (fun C _ ↦ by
        induction C using Quotient.inductionOn' with
        | h x =>
          congr 1
          refine Finset.card_bij (fun z _ ↦ ζ₁⁻¹ z) (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ ?_)
            (fun y hy ↦ ?_)
          · simp only [cosetClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact Quotient.sound ((hrel_iff z x).mp (Quotient.exact hz))
          · exact ζ₁⁻¹.injective h
          · simp only [cosetClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            refine ⟨ζ₁ y, ?_, perm_inv_apply_self ζ₁ y⟩
            have hrel : (cosetComponentSetoid τ).r (ζ₁⁻¹ x) (ζ₁⁻¹ (ζ₁ y)) := by
              rw [perm_inv_apply_self]; exact (cosetComponentSetoid τ).symm (Quotient.exact hy)
            exact Quotient.sound
              ((cosetComponentSetoid (ζ₁ * τ * ζ₂)).symm ((hrel_iff x (ζ₁ y)).mpr hrel)))

/-! ### Pairing delta indicators, compact symplectic group, and odd-moment vanishing -/

/-- Orthogonal pairing contraction indicator $\delta_\sigma(i) \in \{0, 1\} \subset \mathbb{R}$,
equal to `1` iff $i_{\sigma(2r)} = i_{\sigma(2r+1)}$ for all $r < d$. -/
def orthoPairingDelta {d N : ℕ} (σ : CanonicalPairing d) (i : Fin (2 * d) → Fin N) : ℝ := by
  classical
  exact if ∀ r : Fin d, i (σ.1 ⟨2 * r, by omega⟩) = i (σ.1 ⟨2 * r + 1, by omega⟩) then 1 else 0

/-- Symplectic pairing contraction $\delta^{\mathrm{Sp}}_\sigma(i) \in \{-1, 0, 1\} \subset
\mathbb{C}$, defined as $\prod_{r=0}^{d-1} \omega(e_{i_{\sigma(2r)}}, e_{i_{\sigma(2r+1)}})$. -/
def sympPairingDelta {d N : ℕ} (σ : CanonicalPairing d) (i : Fin (2 * d) → Fin N ⊕ Fin N) : ℂ :=
  ∏ r : Fin d, TauCeti.stdSymplecticBilinForm ℂ N
    (Pi.single (i (σ.1 ⟨2 * r, by omega⟩)) 1) (Pi.single (i (σ.1 ⟨2 * r + 1, by omega⟩)) 1)

/-- The compact symplectic subgroup
$\mathrm{Sp}(N) = \mathrm{U}(2N) \cap \mathrm{Sp}(2N, \mathbb{C}) \le \mathrm{U}(2N)$. -/
def compactSymplecticSubgroup (N : ℕ) : Subgroup (Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ) where
  carrier := {g |
    (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)ᵀ * Matrix.J (Fin N) ℂ *
      (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) = Matrix.J (Fin N) ℂ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Submonoid.coe_mul, Matrix.transpose_mul] at *
    calc (b : Matrix _ _ ℂ)ᵀ * (a : Matrix _ _ ℂ)ᵀ * Matrix.J (Fin N) ℂ *
          ((a : Matrix _ _ ℂ) * (b : Matrix _ _ ℂ))
        = (b : Matrix _ _ ℂ)ᵀ * ((a : Matrix _ _ ℂ)ᵀ * Matrix.J (Fin N) ℂ *
            (a : Matrix _ _ ℂ)) * (b : Matrix _ _ ℂ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.J (Fin N) ℂ := by rw [ha, hb]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    let A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := g.1
    let B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
      ((g⁻¹ : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ) : Matrix _ _ ℂ)
    have hmul : A * B = 1 := congrArg Subtype.val (mul_inv_cancel g)
    have ht : Bᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    calc Bᵀ * Matrix.J (Fin N) ℂ * B = Bᵀ * (Aᵀ * Matrix.J (Fin N) ℂ * A) * B := by rw [hg]
      _ = (Bᵀ * Aᵀ) * Matrix.J (Fin N) ℂ * (A * B) := by simp only [Matrix.mul_assoc]
      _ = Matrix.J (Fin N) ℂ := by rw [ht, hmul, Matrix.one_mul, Matrix.mul_one]

/-- Membership characterization for `Weingarten.compactSymplecticSubgroup`. -/
theorem mem_compactSymplecticSubgroup_iff {N : ℕ} {g : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ} :
    g ∈ compactSymplecticSubgroup N ↔
      (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)ᵀ * Matrix.J (Fin N) ℂ *
        (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) = Matrix.J (Fin N) ℂ :=
  Iff.rfl

/-- The compact symplectic group
$\mathrm{Sp}(N) = \mathrm{U}(2N) \cap \mathrm{Sp}(2N, \mathbb{C})$. -/
abbrev CompactSymplecticGroup (N : ℕ) : Type := compactSymplecticSubgroup N

/-- `compactSymplecticSubgroup N` is closed in `Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ`. -/
theorem isClosed_compactSymplecticSubgroup (N : ℕ) :
    IsClosed (compactSymplecticSubgroup N : Set (Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ)) :=
  isClosed_singleton.preimage
    (((continuous_subtype_val.matrix_transpose).matrix_mul continuous_const).matrix_mul
      continuous_subtype_val)

instance (N : ℕ) : CompactSpace (CompactSymplecticGroup N) :=
  isCompact_iff_compactSpace.mp (isClosed_compactSymplecticSubgroup N).isCompact

/-- Odd-degree monomial integrals over $\mathrm{O}(N)$ vanish identically. -/
theorem integral_orthogonalGroup_prod_eq_zero_of_odd {N k : ℕ}
    [MeasurableSpace (Matrix.orthogonalGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.orthogonalGroup (Fin N) ℝ)]
    (hk : Odd k) (i j : Fin k → Fin N) :
    ∫ g : Matrix.orthogonalGroup (Fin N) ℝ,
      ∏ x : Fin k, (g : Matrix (Fin N) (Fin N) ℝ) (i x) (j x) ∂(TauCeti.haarProb _) = 0 := by
  let negOne : Matrix.orthogonalGroup (Fin N) ℝ :=
    ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩
  set I : ℝ := ∫ g : Matrix.orthogonalGroup (Fin N) ℝ,
    ∏ x : Fin k, (g : Matrix (Fin N) (Fin N) ℝ) (i x) (j x) ∂(TauCeti.haarProb _)
  have hshift := MeasureTheory.integral_mul_left_eq_self
    (fun g : Matrix.orthogonalGroup (Fin N) ℝ ↦
      ∏ x : Fin k, (g : Matrix (Fin N) (Fin N) ℝ) (i x) (j x)) negOne (μ := TauCeti.haarProb _)
  have hneg (g : Matrix.orthogonalGroup (Fin N) ℝ) :
      (∏ x : Fin k, ((negOne * g : Matrix.orthogonalGroup (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) (i x) (j x)) =
      -(∏ x : Fin k, (g : Matrix (Fin N) (Fin N) ℝ) (i x) (j x)) := by
    have hmul : ((negOne * g : Matrix.orthogonalGroup (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
        -(g : Matrix (Fin N) (Fin N) ℝ) := by change (negOne.1 * g.1) = -g.1; simp [negOne]
    calc (∏ x : Fin k, ((negOne * g : Matrix.orthogonalGroup (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ) (i x) (j x))
        = ∏ x : Fin k, (-1 : ℝ) * (g : Matrix (Fin N) (Fin N) ℝ) (i x) (j x) :=
          Finset.prod_congr rfl fun x _ ↦ by rw [hmul, Matrix.neg_apply, neg_eq_neg_one_mul]
      _ = (-1 : ℝ) ^ k * ∏ x : Fin k, (g : Matrix (Fin N) (Fin N) ℝ) (i x) (j x) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = -(∏ x : Fin k, (g : Matrix (Fin N) (Fin N) ℝ) (i x) (j x)) := by
          rw [hk.neg_one_pow, neg_one_mul]
  simp_rw [hneg] at hshift; rw [MeasureTheory.integral_neg] at hshift
  change -I = I at hshift; linarith

/-- Odd-degree monomial integrals over $\mathrm{Sp}(N)$ vanish identically. -/
theorem integral_compactSymplecticGroup_prod_eq_zero_of_odd {N k : ℕ}
    [MeasurableSpace (CompactSymplecticGroup N)] [BorelSpace (CompactSymplecticGroup N)]
    (hk : Odd k) (i j : Fin k → Fin N ⊕ Fin N) :
    ∫ g : CompactSymplecticGroup N,
      ∏ x : Fin k, (g.1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (i x) (j x)
        ∂(TauCeti.haarProb _) = 0 := by
  let negOne : CompactSymplecticGroup N :=
    ⟨⟨-1, by rw [Matrix.mem_unitaryGroup_iff]; simp⟩, by
      change (-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)ᵀ * Matrix.J (Fin N) ℂ * (-1) =
        Matrix.J (Fin N) ℂ; simp⟩
  set I : ℂ := ∫ g : CompactSymplecticGroup N,
    ∏ x : Fin k, (g.1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (i x) (j x) ∂(TauCeti.haarProb _)
  have hshift := MeasureTheory.integral_mul_left_eq_self
    (fun g : CompactSymplecticGroup N ↦
      ∏ x : Fin k, (g.1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (i x) (j x))
    negOne (μ := TauCeti.haarProb _)
  have hneg (g : CompactSymplecticGroup N) :
      (∏ x : Fin k, ((negOne * g : CompactSymplecticGroup N).1 :
        Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (i x) (j x)) =
      -(∏ x : Fin k, (g.1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (i x) (j x)) := by
    have hmul : ((negOne * g : CompactSymplecticGroup N).1 :
        Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) =
        -(g.1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) := by simp [negOne]
    calc (∏ x : Fin k, ((negOne * g : CompactSymplecticGroup N).1 :
          Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (i x) (j x))
        = ∏ x : Fin k, (-1 : ℂ) * (g.1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (i x) (j x) :=
          Finset.prod_congr rfl fun x _ ↦ by rw [hmul, Matrix.neg_apply, neg_eq_neg_one_mul]
      _ = (-1 : ℂ) ^ k * ∏ x : Fin k,
            (g.1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (i x) (j x) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = -(∏ x : Fin k, (g.1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (i x) (j x)) := by
          rw [hk.neg_one_pow, neg_one_mul]
  simp_rw [hneg] at hshift; rw [MeasureTheory.integral_neg] at hshift; change -I = I at hshift
  exact (mul_eq_zero.mp (by linear_combination -hshift : (2 : ℂ) * I = 0)).resolve_left
    (by norm_num)

end Weingarten
