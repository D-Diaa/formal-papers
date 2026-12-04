module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import PaperLib.GroupTheory.Braid.VirtualBraid.Unrestricted

import PaperLib.GroupTheory.Braid.DerivedPerfect
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Pure Unrestricted Virtual Braid Decompositions and Free-Group Swap Factorization

This module establishes the Bardakov–Bellingeri–Damiani structural decompositions for the pure
unrestricted virtual braid group $UVP_n$ and the unrestricted virtual braid group $UVB_n$,
deduces torsion-freeness of $UVP_n$ and non-injectivity of the canonical maps from $WB_n$ and
$B_n$ for $n \ge 3$, and proves the involutive-swap word factorization lemma in free groups
under standard Lean axioms:

1. **Direct-product and right-angled Artin realizations of $UVP_n$**:
   `OrderedPair n` indexes the $n(n-1)/2$ unordered pairs $0 \le i < j < n$,
   `PureProd n := ∀ p : OrderedPair n, FreeGroup Bool` models $\prod_{i<j} F_2$ with the
   permutation action `pureProdPermAct n`, yielding
   `semidirectProdEquiv : UnrestrictedVirtualBraidGroup n ≃* PureProd n ⋊ Equiv.Perm (Fin n)`,
   `pureEquivDirectProd : pureSubgroup n ≃* PureProd n`,
   `DistinctPair n`, `pureCommGraph n` (with `pureCommGraph_adj`),
   `pureEquivRAAG : pureSubgroup n ≃* (pureCommGraph n).RightAngledArtinGroup`,
   `semidirectEquiv : UnrestrictedVirtualBraidGroup n ≃* pureSubgroup n ⋊ Equiv.Perm (Fin n)`,
   torsion-freeness `isMulTorsionFree_pureSubgroup`, and non-injectivity
   `not_injective_ofWelded_of_three_le` and `not_injective_ofBraid_of_three_le`.
2. **Involutive-swap word factorization in free groups**:
   `PaperLib.FreeGroup.exists_eq_mul_inv_map_of_mul_map_eq_one` and its rank-2 specialization
   `PaperLib.FreeGroup.exists_eq_mul_swap_inv`.

## Main declarations

- `PaperLib.Group.UnrestrictedVirtualBraidGroup.OrderedPair`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.PureProd`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.pureProdGen`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.pureProdPermAct`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.semidirectProdEquiv`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.pureEquivDirectProd`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.DistinctPair`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.pureCommGraph`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.pureCommGraph_adj`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.pureEquivRAAG`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.permConjAct`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.semidirectEquiv`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.isMulTorsionFree_pureSubgroup`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.not_injective_ofWelded_of_three_le`,
  `PaperLib.Group.UnrestrictedVirtualBraidGroup.not_injective_ofBraid_of_three_le`.
- `PaperLib.FreeGroup.exists_eq_mul_inv_map_of_mul_map_eq_one`,
  `PaperLib.FreeGroup.exists_eq_mul_swap_inv`.

## References

- V. G. Bardakov, P. Bellingeri, and C. Damiani,
  *Unrestricted virtual braids, fused links and other quotients of virtual braid groups*,
  J. Knot Theory Ramifications 24 (2015), 1550063, doi:10.1142/s0218216515500637.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics,
  Springer (2001), doi:10.1007/978-3-642-61896-3.
-/

public section

namespace PaperLib

open TauCeti.BraidGroup

namespace Group

namespace UnrestrictedVirtualBraidGroup

section StructureDecompositions

/-- Ordered pairs `(fst, snd)` in `Fin n` with `fst < snd`, indexing the `n(n - 1)/2` free
rank-2 factors of $UVP_n$. -/
@[ext]
structure OrderedPair (n : ℕ) : Type where
  /-- First strand index. -/
  fst : Fin n
  /-- Second strand index. -/
  snd : Fin n
  /-- Strict ordering `fst < snd`. -/
  lt : fst < snd
  deriving DecidableEq

/-- `OrderedPair n` is finite for every `n : ℕ`. -/
instance instFintypeOrderedPair (n : ℕ) : Fintype (OrderedPair n) :=
  Fintype.ofEquiv { p : Fin n × Fin n // p.1 < p.2 }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨(p.fst, p.snd), p.lt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The direct product $\prod_{0 \le i < j < n} F_2$ of $n(n - 1)/2$ copies of the free group
`FreeGroup Bool` on two generators. -/
abbrev PureProd (n : ℕ) : Type := ∀ _ : OrderedPair n, FreeGroup Bool

/-- Standard generator $g_{i,j} \in \mathrm{PureProd}(n)$ for distinct `i, j : Fin n`:
places `FreeGroup.of false` (resp. `FreeGroup.of true`) at `(i, j)` (resp. `(j, i)`). -/
def pureProdGen {n : ℕ} (i j : Fin n) (hij : i ≠ j) : PureProd n :=
  if h : i < j then
    Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) ⟨i, j, h⟩ (FreeGroup.of false)
  else
    Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool)
      ⟨j, i, lt_of_le_of_ne (not_lt.mp h) hij.symm⟩ (FreeGroup.of true)

/-- Evaluating `pureProdGen i j hij` when `i < j`. -/
theorem pureProdGen_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    pureProdGen i j (ne_of_lt hij) =
      Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) ⟨i, j, hij⟩
        (FreeGroup.of false) := by
  rw [pureProdGen, dite_eq_left hij]

/-- Evaluating `pureProdGen i j hij` when `j < i`. -/
theorem pureProdGen_of_gt {n : ℕ} {i j : Fin n} (hji : j < i) :
    pureProdGen i j (ne_of_gt hji) =
      Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) ⟨j, i, hji⟩
        (FreeGroup.of true) := by
  rw [pureProdGen, dite_eq_right (not_lt.mpr (le_of_lt hji))]

private def swapBoolAut : MulAut (FreeGroup Bool) :=
  FreeGroup.freeGroupCongr (Equiv.swap false true)

private lemma swapBoolAut_apply_of (b : Bool) :
    swapBoolAut (FreeGroup.of b) = FreeGroup.of (!b) := by
  cases b <;> simp [swapBoolAut, FreeGroup.freeGroupCongr_apply]

private lemma swapBoolAut_involutive (w : FreeGroup Bool) : swapBoolAut (swapBoolAut w) = w := by
  have h : (swapBoolAut.toMonoidHom).comp swapBoolAut.toMonoidHom = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun b ↦ by
      change swapBoolAut (swapBoolAut (FreeGroup.of b)) = FreeGroup.of b
      rw [swapBoolAut_apply_of, swapBoolAut_apply_of, Bool.not_not]
  exact DFunLike.congr_fun h w

private def permOrderedPair {n : ℕ} (s : Equiv.Perm (Fin n)) (p : OrderedPair n) :
    OrderedPair n :=
  if h : s p.fst < s p.snd then ⟨s p.fst, s p.snd, h⟩
  else ⟨s p.snd, s p.fst, lt_of_le_of_ne (not_lt.mp h) (s.injective.ne (ne_of_lt p.lt)).symm⟩

private lemma permOrderedPair_one {n : ℕ} (p : OrderedPair n) : permOrderedPair 1 p = p := by
  ext <;> simp [permOrderedPair, p.lt]

private lemma permOrderedPair_mul {n : ℕ} (s t : Equiv.Perm (Fin n)) (p : OrderedPair n) :
    permOrderedPair (s * t) p = permOrderedPair s (permOrderedPair t p) := by
  unfold permOrderedPair
  by_cases ht : t p.fst < t p.snd <;> by_cases hst : s (t p.fst) < s (t p.snd)
  · simp [ht, hst]
  · simp [ht, hst]
  · have hneg : ¬ s (t p.snd) < s (t p.fst) := not_lt.mpr (le_of_lt hst)
    simp [ht, hst, hneg]
  · have hpos : s (t p.snd) < s (t p.fst) :=
      lt_of_le_of_ne (not_lt.mp hst) (s.injective.ne (t.injective.ne (ne_of_lt p.lt))).symm
    simp [ht, hst, hpos]

private def permFlip {n : ℕ} (s : Equiv.Perm (Fin n)) (p : OrderedPair n) : Bool :=
  decide (s p.snd < s p.fst)

private def boolAut (b : Bool) : MulAut (FreeGroup Bool) :=
  if b then swapBoolAut else 1

private lemma boolAut_false : boolAut false = 1 := rfl

private lemma boolAut_mul (b₁ b₂ : Bool) : boolAut (xor b₁ b₂) = boolAut b₁ * boolAut b₂ := by
  cases b₁ <;> cases b₂
  · rfl
  · simp [boolAut]
  · simp [boolAut]
  · change 1 = swapBoolAut * swapBoolAut
    apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro x
    exact (swapBoolAut_involutive (FreeGroup.of x)).symm

private lemma permFlip_one {n : ℕ} (p : OrderedPair n) : permFlip 1 p = false := by
  simp [permFlip, not_lt.mpr (le_of_lt p.lt)]

private lemma permFlip_mul {n : ℕ} (s t : Equiv.Perm (Fin n)) (p : OrderedPair n) :
    permFlip (s * t) p = xor (permFlip s (permOrderedPair t p)) (permFlip t p) := by
  unfold permFlip permOrderedPair
  by_cases ht : t p.fst < t p.snd <;> by_cases hst : s (t p.fst) < s (t p.snd)
  · simp [ht, not_lt.mpr (le_of_lt ht), not_lt.mpr (le_of_lt hst)]
  · have hgt : s (t p.snd) < s (t p.fst) :=
      lt_of_le_of_ne (not_lt.mp hst) (s.injective.ne (t.injective.ne (ne_of_lt p.lt))).symm
    simp [ht, hgt, not_lt.mpr (le_of_lt ht)]
  · have hgt : t p.snd < t p.fst :=
      lt_of_le_of_ne (not_lt.mp ht) (t.injective.ne (ne_of_lt p.lt)).symm
    simp [ht, hgt, hst, not_lt.mpr (le_of_lt hst)]
  · have hgt : t p.snd < t p.fst :=
      lt_of_le_of_ne (not_lt.mp ht) (t.injective.ne (ne_of_lt p.lt)).symm
    have hst' : s (t p.snd) < s (t p.fst) :=
      lt_of_le_of_ne (not_lt.mp hst) (s.injective.ne (t.injective.ne (ne_of_lt p.lt))).symm
    simp [ht, hgt, hst, hst']

private def pureProdPermHom {n : ℕ} (s : Equiv.Perm (Fin n)) : PureProd n →* PureProd n where
  toFun f q := boolAut (permFlip s (permOrderedPair s⁻¹ q)) (f (permOrderedPair s⁻¹ q))
  map_one' := funext fun q ↦ by simp
  map_mul' f g := funext fun q ↦ by simp

private lemma pureProdPermHom_one (n : ℕ) : pureProdPermHom (1 : Equiv.Perm (Fin n)) =
    MonoidHom.id _ := MonoidHom.ext fun f ↦ funext fun q ↦ by
  simp [pureProdPermHom, permOrderedPair_one, permFlip_one, boolAut_false]

private lemma pureProdPermHom_mul {n : ℕ} (s t : Equiv.Perm (Fin n)) :
    pureProdPermHom (s * t) = (pureProdPermHom s).comp (pureProdPermHom t) :=
  MonoidHom.ext fun f ↦ funext fun q ↦ by
    simp only [pureProdPermHom, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    have hp : permOrderedPair (s * t)⁻¹ q = permOrderedPair t⁻¹ (permOrderedPair s⁻¹ q) := by
      rw [mul_inv_rev, permOrderedPair_mul]
    have hfl : permFlip (s * t) (permOrderedPair (s * t)⁻¹ q) =
        xor (permFlip s (permOrderedPair s⁻¹ q))
          (permFlip t (permOrderedPair t⁻¹ (permOrderedPair s⁻¹ q))) := by
      rw [hp, permFlip_mul]
      have hid : permOrderedPair t (permOrderedPair t⁻¹ (permOrderedPair s⁻¹ q)) =
          permOrderedPair s⁻¹ q := by
        rw [← permOrderedPair_mul, mul_inv_cancel, permOrderedPair_one]
      rw [hid]
    rw [hfl, boolAut_mul, hp]; rfl

/-- The natural permutation action of `Equiv.Perm (Fin n)` on `PureProd n`, permuting unordered
pairs and swapping the two generators of `FreeGroup Bool` whenever an ordered pair is reversed. -/
def pureProdPermAct (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (PureProd n) where
  toFun s :=
    { toFun := pureProdPermHom s
      invFun := pureProdPermHom s⁻¹
      left_inv := fun f ↦ by
        change ((pureProdPermHom s⁻¹).comp (pureProdPermHom s)) f = f
        rw [← pureProdPermHom_mul, inv_mul_cancel, pureProdPermHom_one]; rfl
      right_inv := fun f ↦ by
        change ((pureProdPermHom s).comp (pureProdPermHom s⁻¹)) f = f
        rw [← pureProdPermHom_mul, mul_inv_cancel, pureProdPermHom_one]; rfl
      map_mul' := map_mul (pureProdPermHom s) }
  map_one' := MulEquiv.toMonoidHom_injective (pureProdPermHom_one n)
  map_mul' s t := MulEquiv.toMonoidHom_injective (pureProdPermHom_mul s t)

/-- `pureProdPermAct n s` maps `pureProdGen i j hij` to `pureProdGen (s i) (s j)`. -/
@[simp, grind =] theorem pureProdPermAct_pureProdGen {n : ℕ} (s : Equiv.Perm (Fin n))
    (i j : Fin n) (hij : i ≠ j) :
    pureProdPermAct n s (pureProdGen i j hij) = pureProdGen (s i) (s j) (s.injective.ne hij) := by
  have heval : ∀ (p : OrderedPair n) (b : Bool),
      pureProdPermAct n s (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool)
        p (FreeGroup.of b)) =
        Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool)
          (permOrderedPair s p) (FreeGroup.of (xor (permFlip s p) b)) := fun p b ↦ by
    funext q
    change boolAut (permFlip s (permOrderedPair s⁻¹ q))
      (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool)
        p (FreeGroup.of b) (permOrderedPair s⁻¹ q)) = _
    by_cases hq : q = permOrderedPair s p
    · subst hq
      have hinv : permOrderedPair s⁻¹ (permOrderedPair s p) = p := by
        rw [← permOrderedPair_mul, inv_mul_cancel, permOrderedPair_one]
      rw [hinv, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      cases permFlip s p <;> cases b <;> simp [boolAut, swapBoolAut_apply_of]
    · have hinv : permOrderedPair s⁻¹ q ≠ p := fun h ↦ hq (by
        have := congrArg (permOrderedPair s) h
        rwa [← permOrderedPair_mul, mul_inv_cancel, permOrderedPair_one] at this)
      rw [Pi.mulSingle_eq_of_ne hinv, Pi.mulSingle_eq_of_ne hq, map_one]
  by_cases hlt : i < j
  · rw [pureProdGen_of_lt hlt, heval]
    by_cases hslt : s i < s j
    · rw [pureProdGen_of_lt hslt]
      have hp : permOrderedPair s ⟨i, j, hlt⟩ = ⟨s i, s j, hslt⟩ := by
        simp [permOrderedPair, hslt]
      have hf : permFlip s ⟨i, j, hlt⟩ = false := by
        simp [permFlip, not_lt.mpr (le_of_lt hslt)]
      rw [hp, hf]; rfl
    · have hsgt : s j < s i := lt_of_le_of_ne (not_lt.mp hslt) (s.injective.ne hij).symm
      rw [pureProdGen_of_gt hsgt]
      have hp : permOrderedPair s ⟨i, j, hlt⟩ = ⟨s j, s i, hsgt⟩ := by
        simp [permOrderedPair, hslt]
      have hf : permFlip s ⟨i, j, hlt⟩ = true := by simp [permFlip, hsgt]
      rw [hp, hf]; rfl
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
    rw [pureProdGen_of_gt hji, heval]
    by_cases hslt : s i < s j
    · rw [pureProdGen_of_lt hslt]
      have hp : permOrderedPair s ⟨j, i, hji⟩ = ⟨s i, s j, hslt⟩ := by
        simp [permOrderedPair, not_lt.mpr (le_of_lt hslt)]
      have hf : permFlip s ⟨j, i, hji⟩ = true := by simp [permFlip, hslt]
      rw [hp, hf]; rfl
    · have hsgt : s j < s i := lt_of_le_of_ne (not_lt.mp hslt) (s.injective.ne hij).symm
      rw [pureProdGen_of_gt hsgt]
      have hp : permOrderedPair s ⟨j, i, hji⟩ = ⟨s j, s i, hsgt⟩ := by
        simp [permOrderedPair, hsgt]
      have hf : permFlip s ⟨j, i, hji⟩ = false := by
        simp [permFlip, not_lt.mpr (le_of_lt hsgt)]
      rw [hp, hf]; rfl

private lemma commute_pureProdGen_of_ne {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hne1 : i ≠ k ∨ j ≠ l) (hne2 : i ≠ l ∨ j ≠ k) :
    Commute (pureProdGen i j hij) (pureProdGen k l hkl) := by
  have hpi : ∀ (p q : OrderedPair n) (x y : FreeGroup Bool),
      p ≠ q →
      Commute (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p x)
        (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) q y) := fun p q x y hpq ↦ by
    rw [commute_iff_eq]; funext r
    by_cases hrp : r = p
    · subst hrp; simp [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hpq]
    · by_cases hrq : r = q
      · subst hrq; simp [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hpq)]
      · simp [Pi.mulSingle_eq_of_ne hrp, Pi.mulSingle_eq_of_ne hrq]
  by_cases h1 : i < j <;> by_cases h2 : k < l
  · rw [pureProdGen_of_lt h1, pureProdGen_of_lt h2]
    exact hpi _ _ _ _ (fun h ↦ by have hp := OrderedPair.ext_iff.mp h; tauto)
  · have h2' : l < k := lt_of_le_of_ne (not_lt.mp h2) hkl.symm
    rw [pureProdGen_of_lt h1, pureProdGen_of_gt h2']
    exact hpi _ _ _ _ (fun h ↦ by have hp := OrderedPair.ext_iff.mp h; tauto)
  · have h1' : j < i := lt_of_le_of_ne (not_lt.mp h1) hij.symm
    rw [pureProdGen_of_gt h1', pureProdGen_of_lt h2]
    exact hpi _ _ _ _ (fun h ↦ by have hp := OrderedPair.ext_iff.mp h; tauto)
  · have h1' : j < i := lt_of_le_of_ne (not_lt.mp h1) hij.symm
    have h2' : l < k := lt_of_le_of_ne (not_lt.mp h2) hkl.symm
    rw [pureProdGen_of_gt h1', pureProdGen_of_gt h2']
    exact hpi _ _ _ _ (fun h ↦ by have hp := OrderedPair.ext_iff.mp h; tauto)

private def toSemidirectProdHom (n : ℕ) :
    UnrestrictedVirtualBraidGroup n →* PureProd n ⋊[pureProdPermAct n] Equiv.Perm (Fin n) :=
  let fs : Fin (n - 1) → PureProd n ⋊[pureProdPermAct n] Equiv.Perm (Fin n) :=
    fun i ↦ ⟨(pureProdGen (strand i) (strandSucc i) (strand_ne_strandSucc i))⁻¹, transposition i⟩
  let fr : Fin (n - 1) → PureProd n ⋊[pureProdPermAct n] Equiv.Perm (Fin n) :=
    fun i ↦ ⟨1, transposition i⟩
  have htr : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 < j.1 ∨ (j : ℕ) + 1 < i.1 →
      transposition i (strand j) = strand j ∧ transposition i (strandSucc j) = strandSucc j := by
    intro i j hij
    have h1 : strand j ≠ strand i := Fin.ne_of_val_ne (by simp; omega)
    have h2 : strand j ≠ strandSucc i := Fin.ne_of_val_ne (by simp; omega)
    have h3 : strandSucc j ≠ strand i := Fin.ne_of_val_ne (by simp; omega)
    have h4 : strandSucc j ≠ strandSucc i := Fin.ne_of_val_ne (by simp; omega)
    exact ⟨by rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2],
      by rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h3 h4]⟩
  have hp_congr : ∀ {a₁ a₂ b₁ b₂ : Fin n} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂),
      a₁ = a₂ → b₁ = b₂ → pureProdGen a₁ b₁ h₁ = pureProdGen a₂ b₂ h₂ := by
    rintro a₁ a₂ b₁ b₂ h₁ h₂ rfl rfl; rfl
  lift fs fr
    (fun {i j} hij ↦ by
      refine SemidirectProduct.ext ?_ (transposition_mul_transposition_comm (Or.inl (by omega)))
      simp only [fs, SemidirectProduct.mul_left, map_inv, pureProdPermAct_pureProdGen]
      have h1 : pureProdGen (transposition i (strand j)) (transposition i (strandSucc j))
          ((transposition i).injective.ne (strand_ne_strandSucc j)) =
          pureProdGen (strand j) (strandSucc j) (strand_ne_strandSucc j) :=
        hp_congr _ _ (htr (Or.inl hij)).1 (htr (Or.inl hij)).2
      have h2 : pureProdGen (transposition j (strand i)) (transposition j (strandSucc i))
          ((transposition j).injective.ne (strand_ne_strandSucc i)) =
          pureProdGen (strand i) (strandSucc i) (strand_ne_strandSucc i) :=
        hp_congr _ _ (htr (Or.inr hij)).1 (htr (Or.inr hij)).2
      rw [h1, h2]
      have hne1 : strand i ≠ strand j ∨ strandSucc i ≠ strandSucc j :=
        Or.inl (Fin.ne_of_val_ne (by simp; omega))
      have hne2 : strand i ≠ strandSucc j ∨ strandSucc i ≠ strand j :=
        Or.inl (Fin.ne_of_val_ne (by simp; omega))
      exact ((commute_pureProdGen_of_ne (strand_ne_strandSucc i) (strand_ne_strandSucc j)
        hne1 hne2).inv_left.inv_right).eq)
    (fun {i j} hij ↦ by
      have hsj : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
      have h02 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
      have h12 : strandSucc i ≠ strandSucc j := hsj ▸ strand_ne_strandSucc j
      have hti_sj : transposition i (strand j) = strand i := by
        rw [hsj, transposition_apply_strandSucc]
      have hti_ssj : transposition i (strandSucc j) = strandSucc j := by
        rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
      have htj_si : transposition j (strand i) = strand i := by
        rw [transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne (hsj ▸ strand_ne_strandSucc i) h02]
      have htj_ssi : transposition j (strandSucc i) = strandSucc j := by
        rw [← hsj, transposition_apply_strand]
      refine SemidirectProduct.ext ?_ (transposition_braid (Or.inl hij))
      simp only [fs, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_inv,
        pureProdPermAct_pureProdGen, Equiv.Perm.mul_apply]
      have he1 : pureProdGen (transposition i (strand j)) (transposition i (strandSucc j))
          ((transposition i).injective.ne (strand_ne_strandSucc j)) =
          pureProdGen (strand i) (strandSucc j) h02 := hp_congr _ _ hti_sj hti_ssj
      have he2 : pureProdGen (transposition i (transposition j (strand i)))
          (transposition i (transposition j (strandSucc i)))
          ((transposition i).injective.ne
            ((transposition j).injective.ne (strand_ne_strandSucc i))) =
          pureProdGen (strandSucc i) (strandSucc j) h12 := by
        refine hp_congr _ _ ?_ ?_
        · rw [htj_si, transposition_apply_strand]
        · rw [htj_ssi, hti_ssj]
      have he3 : pureProdGen (transposition j (strand i)) (transposition j (strandSucc i))
          ((transposition j).injective.ne (strand_ne_strandSucc i)) =
          pureProdGen (strand i) (strandSucc j) h02 := hp_congr _ _ htj_si htj_ssi
      have he4 : pureProdGen (transposition j (transposition i (strand j)))
          (transposition j (transposition i (strandSucc j)))
          ((transposition j).injective.ne
            ((transposition i).injective.ne (strand_ne_strandSucc j))) =
          pureProdGen (strand i) (strandSucc i) (strand_ne_strandSucc i) := by
        refine hp_congr _ _ ?_ ?_
        · rw [hti_sj, htj_si]
        · rw [hti_ssj, ← hsj, transposition_apply_strandSucc, hsj]
      have h01_eq : pureProdGen (strandSucc i) (strandSucc j) h12 =
          pureProdGen (strand j) (strandSucc j) (strand_ne_strandSucc j) :=
        hp_congr _ _ hsj.symm rfl
      rw [he1, he2, he3, he4, h01_eq]
      have hc01_02 : Commute (pureProdGen (strand i) (strandSucc i) (strand_ne_strandSucc i))⁻¹
          (pureProdGen (strand i) (strandSucc j) h02)⁻¹ :=
        (commute_pureProdGen_of_ne _ _ (Or.inr h12) (Or.inl h02)).inv_left.inv_right
      have hc01_12 : Commute (pureProdGen (strand i) (strandSucc i) (strand_ne_strandSucc i))⁻¹
          (pureProdGen (strand j) (strandSucc j) (strand_ne_strandSucc j))⁻¹ := by
        rw [← h01_eq]
        exact (commute_pureProdGen_of_ne _ _ (Or.inl (strand_ne_strandSucc i))
          (Or.inl h02)).inv_left.inv_right
      have hc02_12 : Commute (pureProdGen (strand i) (strandSucc j) h02)⁻¹
          (pureProdGen (strand j) (strandSucc j) (strand_ne_strandSucc j))⁻¹ := by
        rw [← h01_eq]
        exact (commute_pureProdGen_of_ne _ _ (Or.inl (strand_ne_strandSucc i))
          (Or.inl h02)).inv_left.inv_right
      rw [mul_assoc, hc02_12.eq, ← mul_assoc, hc01_12.eq, mul_assoc, hc01_02.eq, ← mul_assoc])
    (fun i ↦ by refine SemidirectProduct.ext (by simp [fr]) (transposition_mul_self i))
    (fun {i j} hij ↦ by
      refine SemidirectProduct.ext (by simp [fr])
        (transposition_mul_transposition_comm (Or.inl (by omega))))
    (fun {i j} hij ↦ by
      refine SemidirectProduct.ext (by simp [fr]) (transposition_braid (Or.inl hij)))
    (fun {i j} hij ↦ by
      refine SemidirectProduct.ext ?_ (transposition_mul_transposition_comm (by omega))
      simp only [fs, fr, SemidirectProduct.mul_left, map_one, mul_one, one_mul, map_inv,
        pureProdPermAct_pureProdGen]
      rw [hp_congr _ _ (htr hij.symm).1 (htr hij.symm).2])
    (fun {i j} hij ↦ by
      have hsj : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
      have h02 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
      have h12 : strandSucc i ≠ strandSucc j := hsj ▸ strand_ne_strandSucc j
      have htj_si : transposition j (strand i) = strand i := by
        rw [transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne (hsj ▸ strand_ne_strandSucc i) h02]
      have htj_ssi : transposition j (strandSucc i) = strandSucc j := by
        rw [← hsj, transposition_apply_strand]
      have hti_ssj : transposition i (strandSucc j) = strandSucc j := by
        rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
      refine SemidirectProduct.ext ?_ (transposition_braid (Or.inl hij))
      simp only [fs, fr, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_one,
        mul_one, one_mul, map_inv, pureProdPermAct_pureProdGen, Equiv.Perm.mul_apply]
      congr 1; refine hp_congr _ _ ?_ ?_
      · rw [htj_si, transposition_apply_strand, ← hsj]
      · rw [htj_ssi, hti_ssj])
    (fun {i j} hij ↦ by
      have hsj : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
      have h02 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
      have h12 : strandSucc i ≠ strandSucc j := hsj ▸ strand_ne_strandSucc j
      have hti_sj : transposition i (strand j) = strand i := by
        rw [hsj, transposition_apply_strandSucc]
      have hti_ssj : transposition i (strandSucc j) = strandSucc j := by
        rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
      have htj_si : transposition j (strand i) = strand i := by
        rw [transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne (hsj ▸ strand_ne_strandSucc i) h02]
      have htj_ssi : transposition j (strandSucc i) = strandSucc j := by
        rw [← hsj, transposition_apply_strand]
      refine SemidirectProduct.ext ?_ (transposition_braid (Or.inl hij))
      simp only [fs, fr, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_one,
        mul_one, one_mul, map_inv, pureProdPermAct_pureProdGen, Equiv.Perm.mul_apply]
      have he1 : pureProdGen (transposition i (strand j)) (transposition i (strandSucc j))
          ((transposition i).injective.ne (strand_ne_strandSucc j)) =
          pureProdGen (strand i) (strandSucc j) h02 := hp_congr _ _ hti_sj hti_ssj
      have he2 : pureProdGen (transposition i (transposition j (strand i)))
          (transposition i (transposition j (strandSucc i)))
          ((transposition i).injective.ne
            ((transposition j).injective.ne (strand_ne_strandSucc i))) =
          pureProdGen (strandSucc i) (strandSucc j) h12 := by
        refine hp_congr _ _ ?_ ?_
        · rw [htj_si, transposition_apply_strand]
        · rw [htj_ssi, hti_ssj]
      have he3 : pureProdGen (transposition j (strand i)) (transposition j (strandSucc i))
          ((transposition j).injective.ne (strand_ne_strandSucc i)) =
          pureProdGen (strand i) (strandSucc j) h02 := hp_congr _ _ htj_si htj_ssi
      have he4 : pureProdGen (strandSucc i) (strandSucc j) h12 =
          pureProdGen (strand j) (strandSucc j) (strand_ne_strandSucc j) :=
        hp_congr _ _ hsj.symm rfl
      rw [he1, he2, he4, he3]
      exact ((commute_pureProdGen_of_ne h02 (strand_ne_strandSucc j)
        (Or.inl (hsj ▸ strand_ne_strandSucc i)) (Or.inl h02)).inv_left.inv_right).eq)
    (fun {i j} hij ↦ by
      have hsj : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
      have h02 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
      have h12 : strandSucc i ≠ strandSucc j := hsj ▸ strand_ne_strandSucc j
      have hti_sj : transposition i (strand j) = strand i := by
        rw [hsj, transposition_apply_strandSucc]
      have hti_ssj : transposition i (strandSucc j) = strandSucc j := by
        rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
      have htj_si : transposition j (strand i) = strand i := by
        rw [transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne (hsj ▸ strand_ne_strandSucc i) h02]
      have htj_ssi : transposition j (strandSucc i) = strandSucc j := by
        rw [← hsj, transposition_apply_strand]
      refine SemidirectProduct.ext ?_ (transposition_braid (Or.inr hij))
      simp only [fs, fr, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_one,
        mul_one, one_mul, map_inv, pureProdPermAct_pureProdGen, Equiv.Perm.mul_apply]
      have he1 : pureProdGen (transposition j (strand i)) (transposition j (strandSucc i))
          ((transposition j).injective.ne (strand_ne_strandSucc i)) =
          pureProdGen (strand i) (strandSucc j) h02 := hp_congr _ _ htj_si htj_ssi
      have he2 : pureProdGen (transposition j (transposition i (strand j)))
          (transposition j (transposition i (strandSucc j)))
          ((transposition j).injective.ne
            ((transposition i).injective.ne (strand_ne_strandSucc j))) =
          pureProdGen (strand i) (strandSucc i) (strand_ne_strandSucc i) := by
        refine hp_congr _ _ ?_ ?_
        · rw [hti_sj, htj_si]
        · rw [hti_ssj, ← hsj, transposition_apply_strandSucc, hsj]
      have he3 : pureProdGen (transposition i (strand j)) (transposition i (strandSucc j))
          ((transposition i).injective.ne (strand_ne_strandSucc j)) =
          pureProdGen (strand i) (strandSucc j) h02 := hp_congr _ _ hti_sj hti_ssj
      rw [he1, he2, he3]
      exact ((commute_pureProdGen_of_ne h02 (strand_ne_strandSucc i)
        (Or.inr h12.symm) (Or.inl (strand_ne_strandSucc i))).inv_left.inv_right).eq)

private lemma toSemidirectProdHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    toSemidirectProdHom n (sigma i) =
      ⟨(pureProdGen (strand i) (strandSucc i) (strand_ne_strandSucc i))⁻¹, transposition i⟩ := by
  rw [toSemidirectProdHom, lift_sigma]

private lemma toSemidirectProdHom_rho {n : ℕ} (i : Fin (n - 1)) :
    toSemidirectProdHom n (rho i) = ⟨1, transposition i⟩ := by
  rw [toSemidirectProdHom, lift_rho]

private lemma toSemidirectProdHom_ofPerm {n : ℕ} (s : Equiv.Perm (Fin n)) :
    toSemidirectProdHom n (ofPerm n s) = SemidirectProduct.inr s := by
  have h : (toSemidirectProdHom n).comp (ofPerm n) = SemidirectProduct.inr :=
    (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
      rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple, ofPerm_transposition,
        toSemidirectProdHom_rho]; rfl
  exact DFunLike.congr_fun h s

private lemma exists_perm_zero_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin n), π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b := by
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ a
  have h0 : π₁ ⟨0, by omega⟩ = a := Equiv.swap_apply_left _ _
  have hne : π₁.symm b ≠ ⟨0, by omega⟩ := fun h ↦
    hab (h0.symm.trans ((Equiv.symm_apply_eq π₁).mp h).symm)
  refine ⟨π₁ * Equiv.swap ⟨1, by omega⟩ (π₁.symm b), ?_, by simp⟩
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) hne.symm, h0]

private lemma toSemidirectProdHom_lambda {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    toSemidirectProdHom n (lambda i j hij) = SemidirectProduct.inl (pureProdGen i j hij) := by
  have hn : 2 ≤ n := by have := i.2; have := j.2; have := Fin.val_ne_of_ne hij; omega
  obtain ⟨π, h0, h1⟩ := exists_perm_zero_one hij
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have hlam : lambda i j hij =
      ofPerm n π * lambda ⟨0, by omega⟩ ⟨1, by omega⟩ h01 * (ofPerm n π)⁻¹ := by
    have hconj := ofPerm_mul_lambda_mul_ofPerm_inv π ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    have hl : lambda (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) (π.injective.ne h01) =
        lambda i j hij := by congr 1
    exact (hconj.trans hl).symm
  have hbase : toSemidirectProdHom n (lambda ⟨0, by omega⟩ ⟨1, by omega⟩ h01) =
      SemidirectProduct.inl (pureProdGen ⟨0, by omega⟩ ⟨1, by omega⟩ h01) := by
    have hadj := lambda_adjacent_lt (⟨0, by omega⟩ : Fin (n - 1)) h01
    rw [hadj, map_mul, map_inv, toSemidirectProdHom_rho, toSemidirectProdHom_sigma]
    have hst0 : strand (n := n) ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp)
    have hst1 : strandSucc (n := n) ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp)
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, one_mul, inv_inv,
        SemidirectProduct.left_inl, pureProdPermAct_pureProdGen,
        inv_eq_of_mul_eq_one_right (transposition_mul_self _), hst0, hst1]
      have hts : transposition (n := n) ⟨0, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
        rw [← hst1, transposition_apply_strandSucc, hst0]
      have hts' : transposition (n := n) ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        rw [← hst0, transposition_apply_strand, hst1]
      have hp : pureProdGen (transposition (n := n) ⟨0, by omega⟩ (transposition ⟨0, by omega⟩
            ⟨0, by omega⟩))
          (transposition (n := n) ⟨0, by omega⟩ (transposition ⟨0, by omega⟩ ⟨1, by omega⟩))
          ((transposition (n := n) ⟨0, by omega⟩).injective.ne
            ((transposition (n := n) ⟨0, by omega⟩).injective.ne h01)) =
          pureProdGen ⟨0, by omega⟩ ⟨1, by omega⟩ h01 := by
        congr 1 <;> simp [hts, hts']
      rw [hp]
    · simp
  rw [hlam, map_mul, map_mul, map_inv, toSemidirectProdHom_ofPerm, hbase, ← map_inv,
    ← SemidirectProduct.inl_aut, pureProdPermAct_pureProdGen]
  congr 2

private def factorHom {n : ℕ} (p : OrderedPair n) :
    FreeGroup Bool →* UnrestrictedVirtualBraidGroup n :=
  FreeGroup.lift fun b ↦
    if b then lambda p.snd p.fst (ne_of_gt p.lt) else lambda p.fst p.snd (ne_of_lt p.lt)

private lemma freeGroup_commute_of_gen {G : Type*} [Group G] {f g : FreeGroup Bool →* G}
    (hgen : ∀ b₁ b₂ : Bool, Commute (f (FreeGroup.of b₁)) (g (FreeGroup.of b₂)))
    (x y : FreeGroup Bool) : Commute (f x) (g y) := by
  have hy : ∀ b₁ : Bool, ∀ v : FreeGroup Bool, Commute (f (FreeGroup.of b₁)) (g v) := by
    intro b₁ v
    induction v using FreeGroup.induction_on with
    | one => rw [map_one]; exact Commute.one_right _
    | of b₂ => exact hgen b₁ b₂
    | inv_of b₂ _ => rw [map_inv]; exact (hgen b₁ b₂).inv_right
    | mul u v ihu ihv => rw [map_mul]; exact ihu.mul_right ihv
  induction x using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_left _
  | of b₁ => exact hy b₁ y
  | inv_of b₁ _ => rw [map_inv]; exact (hy b₁ y).inv_left
  | mul u v ihu ihv => rw [map_mul]; exact ihu.mul_left ihv

private lemma factorHom_commute {n : ℕ} {p q : OrderedPair n} (hpq : p ≠ q)
    (x y : FreeGroup Bool) : Commute (factorHom p x) (factorHom q y) := by
  refine freeGroup_commute_of_gen (fun b₁ b₂ ↦ ?_) x y
  have hrev_ne : p.fst ≠ q.snd ∨ p.snd ≠ q.fst := by
    by_contra h; push Not at h; have := p.lt; have := q.lt; omega
  have hrev_ne' : p.snd ≠ q.fst ∨ p.fst ≠ q.snd := hrev_ne.symm
  cases b₁ <;> cases b₂ <;> simp only [factorHom, FreeGroup.lift_apply_of, Bool.false_eq_true,
    ↓reduceIte]
  · exact commute_lambda_of_ne _ _
      (by by_contra h; push Not at h; exact hpq (OrderedPair.ext h.1 h.2)) hrev_ne
  · exact commute_lambda_of_ne _ _ hrev_ne
      (by by_contra h; push Not at h; exact hpq (OrderedPair.ext h.1 h.2))
  · exact commute_lambda_of_ne _ _ hrev_ne'
      (by by_contra h; push Not at h; exact hpq (OrderedPair.ext h.2 h.1))
  · exact commute_lambda_of_ne _ _
      (by by_contra h; push Not at h; exact hpq (OrderedPair.ext h.2 h.1)) hrev_ne'

private def fromPureProdHom (n : ℕ) : PureProd n →* UnrestrictedVirtualBraidGroup n where
  toFun f := Finset.univ.noncommProd (fun p : OrderedPair n ↦ factorHom p (f p))
    (fun _ _ _ _ hne ↦ factorHom_commute hne _ _)
  map_one' := by
    change Finset.univ.noncommProd (fun p : OrderedPair n ↦ factorHom p 1) _ = 1
    rw [Finset.noncommProd_eq_pow_card Finset.univ (fun p : OrderedPair n ↦ factorHom p 1)
      (fun _ _ _ _ hne ↦ factorHom_commute hne 1 1) 1 (fun p _ ↦ map_one (factorHom p)),
      one_pow]
  map_mul' f g := by
    change Finset.univ.noncommProd (fun p : OrderedPair n ↦ factorHom p (f p * g p)) _ = _
    have hcongr : Finset.univ.noncommProd (fun p : OrderedPair n ↦ factorHom p (f p * g p))
          (fun _ _ _ _ hne ↦ factorHom_commute hne _ _) =
        Finset.univ.noncommProd (fun p ↦ factorHom p (f p) * factorHom p (g p))
          (Finset.noncommProd_mul_distrib_aux
            (fun _ _ _ _ hne ↦ factorHom_commute hne _ _)
            (fun _ _ _ _ hne ↦ factorHom_commute hne _ _)
            (fun _ _ _ _ hne ↦ factorHom_commute hne _ _)) :=
      Finset.noncommProd_congr rfl (fun p _ ↦ map_mul (factorHom p) (f p) (g p)) _
    rw [hcongr]
    exact Finset.noncommProd_mul_distrib (fun p : OrderedPair n ↦ factorHom p (f p))
      (fun p : OrderedPair n ↦ factorHom p (g p))
      (fun _ _ _ _ hne ↦ factorHom_commute hne _ _)
      (fun _ _ _ _ hne ↦ factorHom_commute hne _ _)
      (fun _ _ _ _ hne ↦ factorHom_commute hne _ _)

private lemma fromPureProdHom_mulSingle {n : ℕ} (p : OrderedPair n) (w : FreeGroup Bool) :
    fromPureProdHom n (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w) =
      factorHom p w := by
  have h1 : fromPureProdHom n (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w) =
      Finset.univ.noncommProd (fun q : OrderedPair n ↦
        factorHom q (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w q))
        (fun _ _ _ _ hne ↦ factorHom_commute hne _ _) := rfl
  rw [h1]
  have h2 := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ p)
    (fun q : OrderedPair n ↦
      factorHom q (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w q))
    (fun _ _ _ _ hne ↦ factorHom_commute hne _ _)
  rw [← h2, Pi.mulSingle_eq_same]
  have hzero : (Finset.univ.erase p).noncommProd
      (fun q : OrderedPair n ↦
        factorHom q (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w q))
      (fun _ _ _ _ hxy ↦ factorHom_commute hxy _ _) = 1 := by
    rw [Finset.noncommProd_eq_pow_card (Finset.univ.erase p)
        (fun q : OrderedPair n ↦
          factorHom q (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w q))
        (fun _ _ _ _ hxy ↦ factorHom_commute hxy _ _) 1
        (fun q hq ↦ by
          rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hq) (M := fun _ ↦ FreeGroup Bool),
            map_one]),
      one_pow]
  rw [hzero, mul_one]

private lemma fromPureProdHom_pureProdGen {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    fromPureProdHom n (pureProdGen i j hij) = lambda i j hij := by
  by_cases hlt : i < j
  · rw [pureProdGen_of_lt hlt, fromPureProdHom_mulSingle]
    simp [factorHom]
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
    rw [pureProdGen_of_gt hji, fromPureProdHom_mulSingle]
    simp [factorHom]

private lemma mulSingle_inv_fg {n : ℕ} (p : OrderedPair n) (x : FreeGroup Bool) :
    Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p x⁻¹ =
      (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p x)⁻¹ :=
  (MonoidHom.mulSingle (fun _ : OrderedPair n ↦ FreeGroup Bool) p).map_inv x

private lemma mulSingle_mul_fg {n : ℕ} (p : OrderedPair n) (x y : FreeGroup Bool) :
    Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p (x * y) =
      Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p x *
        Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p y :=
  (MonoidHom.mulSingle (fun _ : OrderedPair n ↦ FreeGroup Bool) p).map_mul x y

private noncomputable def fromSemidirectProdHom (n : ℕ) :
    PureProd n ⋊[pureProdPermAct n] Equiv.Perm (Fin n) →* UnrestrictedVirtualBraidGroup n :=
  SemidirectProduct.lift (fromPureProdHom n) (ofPerm n) fun s ↦ by
    apply MonoidHom.pi_ext; intro p w
    induction w using FreeGroup.induction_on with
    | one => simp
    | of b =>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      cases b
      · have hp : Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p
            (FreeGroup.of false) = pureProdGen p.fst p.snd (ne_of_lt p.lt) :=
          (pureProdGen_of_lt p.lt).symm
        rw [hp, pureProdPermAct_pureProdGen, fromPureProdHom_pureProdGen,
          fromPureProdHom_pureProdGen, ofPerm_mul_lambda_mul_ofPerm_inv]
      · have hp : Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p
            (FreeGroup.of true) = pureProdGen p.snd p.fst (ne_of_gt p.lt) :=
          (pureProdGen_of_gt p.lt).symm
        rw [hp, pureProdPermAct_pureProdGen, fromPureProdHom_pureProdGen,
          fromPureProdHom_pureProdGen, ofPerm_mul_lambda_mul_ofPerm_inv]
    | inv_of b _ =>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [mulSingle_inv_fg p (FreeGroup.of b), map_inv, map_inv, map_inv]
      cases b
      · have hp : Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p
            (FreeGroup.of false) = pureProdGen p.fst p.snd (ne_of_lt p.lt) :=
          (pureProdGen_of_lt p.lt).symm
        have hconj := ofPerm_mul_lambda_mul_ofPerm_inv s p.fst p.snd (ne_of_lt p.lt)
        rw [hp, pureProdPermAct_pureProdGen, fromPureProdHom_pureProdGen,
          fromPureProdHom_pureProdGen]
        rw [show lambda (s p.fst) (s p.snd) (s.injective.ne (ne_of_lt p.lt)) =
          ofPerm n s * lambda p.fst p.snd (ne_of_lt p.lt) * (ofPerm n s)⁻¹ from hconj.symm]
        group
      · have hp : Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p
            (FreeGroup.of true) = pureProdGen p.snd p.fst (ne_of_gt p.lt) :=
          (pureProdGen_of_gt p.lt).symm
        have hconj := ofPerm_mul_lambda_mul_ofPerm_inv s p.snd p.fst (ne_of_gt p.lt)
        rw [hp, pureProdPermAct_pureProdGen, fromPureProdHom_pureProdGen,
          fromPureProdHom_pureProdGen]
        rw [show lambda (s p.snd) (s p.fst) (s.injective.ne (ne_of_gt p.lt)) =
          ofPerm n s * lambda p.snd p.fst (ne_of_gt p.lt) * (ofPerm n s)⁻¹ from hconj.symm]
        group
    | mul u v ihu ihv =>
      rw [mulSingle_mul_fg p u v, map_mul, map_mul, ihu, ihv]

/-- Bardakov–Bellingeri–Damiani semidirect isomorphism
$UVB_n \simeq (\prod_{0 \le i < j < n} F_2) \rtimes \mathfrak{S}_n$. -/
noncomputable def semidirectProdEquiv (n : ℕ) :
    UnrestrictedVirtualBraidGroup n ≃* PureProd n ⋊[pureProdPermAct n] Equiv.Perm (Fin n) :=
  MonoidHom.toMulEquiv (toSemidirectProdHom n) (fromSemidirectProdHom n)
    (hom_ext
      (fun i ↦ by
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, toSemidirectProdHom_sigma]
        change fromPureProdHom n
            (pureProdGen (strand i) (strandSucc i) (strand_ne_strandSucc i))⁻¹ *
          ofPerm n (transposition i) = sigma i
        rw [map_inv, fromPureProdHom_pureProdGen, ofPerm_transposition]
        have hne : (⟨i.1, by have := i.2; omega⟩ : Fin n) ≠
            ⟨i.1 + 1, by have := i.2; omega⟩ := by
          simp [Fin.ext_iff]
        have hadj := lambda_adjacent_lt i hne
        have hlam : lambda (strand i) (strandSucc i) (strand_ne_strandSucc i) =
            rho i * (sigma i)⁻¹ := by
          convert hadj using 2 <;> apply Fin.ext <;> simp
        rw [hlam, mul_inv_rev, inv_inv, rho_inv, mul_assoc, rho_mul_self, mul_one])
      (fun i ↦ by
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, toSemidirectProdHom_rho]
        change fromPureProdHom n 1 * ofPerm n (transposition i) = rho i
        rw [map_one, one_mul, ofPerm_transposition]))
    (SemidirectProduct.hom_ext
      (MonoidHom.pi_ext fun p w ↦ by
        induction w using FreeGroup.induction_on with
        | one => simp
        | of b =>
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromSemidirectProdHom,
            SemidirectProduct.lift_inl]
          cases b
          · have hp : Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p
                (FreeGroup.of false) = pureProdGen p.fst p.snd (ne_of_lt p.lt) :=
              (pureProdGen_of_lt p.lt).symm
            rw [hp, fromPureProdHom_pureProdGen, toSemidirectProdHom_lambda]
          · have hp : Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p
                (FreeGroup.of true) = pureProdGen p.snd p.fst (ne_of_gt p.lt) :=
              (pureProdGen_of_gt p.lt).symm
            rw [hp, fromPureProdHom_pureProdGen, toSemidirectProdHom_lambda]
        | inv_of b _ =>
          rw [mulSingle_inv_fg p (FreeGroup.of b), map_inv, map_inv]
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromSemidirectProdHom,
            SemidirectProduct.lift_inl]
          cases b
          · have hp : Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p
                (FreeGroup.of false) = pureProdGen p.fst p.snd (ne_of_lt p.lt) :=
              (pureProdGen_of_lt p.lt).symm
            rw [hp, fromPureProdHom_pureProdGen, toSemidirectProdHom_lambda]
          · have hp : Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p
                (FreeGroup.of true) = pureProdGen p.snd p.fst (ne_of_gt p.lt) :=
              (pureProdGen_of_gt p.lt).symm
            rw [hp, fromPureProdHom_pureProdGen, toSemidirectProdHom_lambda]
        | mul u v ihu ihv =>
          rw [mulSingle_mul_fg p u v, map_mul, map_mul, ihu, ihv])
      (MonoidHom.ext fun s ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromSemidirectProdHom,
          SemidirectProduct.lift_inr, toSemidirectProdHom_ofPerm]))

/-- Evaluating `semidirectProdEquiv n` on `lambda i j hij` yields `inl (pureProdGen i j hij)`. -/
@[simp, grind =] theorem semidirectProdEquiv_lambda {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    semidirectProdEquiv n (lambda i j hij) = SemidirectProduct.inl (pureProdGen i j hij) :=
  toSemidirectProdHom_lambda i j hij

/-- Evaluating `semidirectProdEquiv n` on `ofPerm n s` yields `inr s`. -/
@[simp, grind =] theorem semidirectProdEquiv_ofPerm {n : ℕ} (s : Equiv.Perm (Fin n)) :
    semidirectProdEquiv n (ofPerm n s) = SemidirectProduct.inr s :=
  toSemidirectProdHom_ofPerm s

/-- The right coordinate of `semidirectProdEquiv n w` equals `permHom n w`. -/
@[simp, grind =] theorem semidirectProdEquiv_right {n : ℕ} (w : UnrestrictedVirtualBraidGroup n) :
    (semidirectProdEquiv n w).right = permHom n w := by
  have h : SemidirectProduct.rightHom.comp (semidirectProdEquiv n).toMonoidHom = permHom n :=
    hom_ext
      (fun i ↦ by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        change (toSemidirectProdHom n (sigma i)).right = permHom n (sigma i)
        rw [toSemidirectProdHom_sigma, permHom_sigma])
      (fun i ↦ by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        change (toSemidirectProdHom n (rho i)).right = permHom n (rho i)
        rw [toSemidirectProdHom_rho, permHom_rho])
  exact DFunLike.congr_fun h w

/-- Inverse of `semidirectProdEquiv n` on `inl (pureProdGen i j hij)` yields `lambda i j hij`. -/
@[simp, grind =] theorem semidirectProdEquiv_symm_inl_pureProdGen {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) :
    (semidirectProdEquiv n).symm (SemidirectProduct.inl (pureProdGen i j hij)) =
      lambda i j hij := by
  apply (semidirectProdEquiv n).injective
  simp

/-- Inverse of `semidirectProdEquiv n` on `inr s` yields `ofPerm n s`. -/
@[simp, grind =] theorem semidirectProdEquiv_symm_inr {n : ℕ} (s : Equiv.Perm (Fin n)) :
    (semidirectProdEquiv n).symm (SemidirectProduct.inr s) = ofPerm n s := by
  apply (semidirectProdEquiv n).injective
  simp

/-- Bardakov–Bellingeri–Damiani direct-product isomorphism
$UVP_n \simeq \prod_{0 \le i < j < n} F_2$. -/
noncomputable def pureEquivDirectProd (n : ℕ) : pureSubgroup n ≃* PureProd n where
  toFun p := (semidirectProdEquiv n p.1).left
  invFun f := ⟨(semidirectProdEquiv n).symm (SemidirectProduct.inl f), by
    rw [mem_pureSubgroup_iff, ← semidirectProdEquiv_right, MulEquiv.apply_symm_apply,
      SemidirectProduct.right_inl]⟩
  left_inv p := Subtype.ext <| (semidirectProdEquiv n).injective <| by
    rw [MulEquiv.apply_symm_apply]
    ext
    · rfl
    · rw [SemidirectProduct.right_inl, semidirectProdEquiv_right, mem_pureSubgroup_iff.mp p.2]
  right_inv f := by
    change (semidirectProdEquiv n ((semidirectProdEquiv n).symm (SemidirectProduct.inl f))).left = f
    rw [MulEquiv.apply_symm_apply, SemidirectProduct.left_inl]
  map_mul' p q := by
    change (semidirectProdEquiv n (p.1 * q.1)).left = _
    rw [map_mul, SemidirectProduct.mul_left, semidirectProdEquiv_right,
      mem_pureSubgroup_iff.mp p.2, map_one, MulAut.one_apply]

/-- Evaluating `pureEquivDirectProd n` on `⟨lambda i j hij, _⟩` gives `pureProdGen i j hij`. -/
@[simp, grind =] theorem pureEquivDirectProd_lambda {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    pureEquivDirectProd n ⟨lambda i j hij, lambda_mem_pureSubgroup i j hij⟩ =
      pureProdGen i j hij := by
  change (semidirectProdEquiv n (lambda i j hij)).left = _
  rw [semidirectProdEquiv_lambda, SemidirectProduct.left_inl]

/-- Evaluating `(pureEquivDirectProd n).symm` on `pureProdGen i j hij` gives `lambda i j hij`. -/
@[simp, grind =] theorem coe_pureEquivDirectProd_symm_pureProdGen {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) :
    ((pureEquivDirectProd n).symm (pureProdGen i j hij) : UnrestrictedVirtualBraidGroup n) =
      lambda i j hij :=
  semidirectProdEquiv_symm_inl_pureProdGen i j hij

/-- Conjugating `p : pureSubgroup n` by `ofPerm n s` corresponds under `pureEquivDirectProd n` to
applying `pureProdPermAct n s`. -/
@[simp, grind =] theorem pureEquivDirectProd_conj {n : ℕ} (s : Equiv.Perm (Fin n))
    (p : pureSubgroup n) :
    pureEquivDirectProd n ⟨ofPerm n s * p.1 * (ofPerm n s)⁻¹,
      (instNormalPureSubgroup n).conj_mem p.1 p.2 (ofPerm n s)⟩ =
      pureProdPermAct n s (pureEquivDirectProd n p) := by
  change (semidirectProdEquiv n (ofPerm n s * p.1 * (ofPerm n s)⁻¹)).left = _
  have hp : semidirectProdEquiv n p.1 = SemidirectProduct.inl (pureEquivDirectProd n p) := by
    ext
    · rfl
    · rw [SemidirectProduct.right_inl, semidirectProdEquiv_right, mem_pureSubgroup_iff.mp p.2]
  rw [map_mul, map_mul, map_inv, semidirectProdEquiv_ofPerm, hp, ← map_inv,
    ← SemidirectProduct.inl_aut, SemidirectProduct.left_inl]

/-- The pure subgroup $UVP_n$ is torsion-free (`IsMulTorsionFree`), as a direct product of copies
of $F_2$. -/
theorem isMulTorsionFree_pureSubgroup (n : ℕ) : IsMulTorsionFree (pureSubgroup n) :=
  (pureEquivDirectProd n).injective.isMulTorsionFree (pureEquivDirectProd n).toMonoidHom

/-- Distinct pairs `(fst, snd)` in `Fin n` with `fst ≠ snd`, indexing the vertices of
`pureCommGraph n` and the pure generators $\lambda_{i,j}$ of $UVP_n$. -/
@[ext]
structure DistinctPair (n : ℕ) : Type where
  /-- First strand index. -/
  fst : Fin n
  /-- Second strand index. -/
  snd : Fin n
  /-- Distinctness condition `fst ≠ snd`. -/
  ne : fst ≠ snd
  deriving DecidableEq

/-- `DistinctPair n` is finite for every `n : ℕ`. -/
instance instFintypeDistinctPair (n : ℕ) : Fintype (DistinctPair n) :=
  Fintype.ofEquiv { p : Fin n × Fin n // p.1 ≠ p.2 }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨(p.fst, p.snd), p.ne⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The commutation graph $\Gamma_n$ of $UVP_n$: vertices are `DistinctPair n` (distinct ordered
pairs `(i, j)` in `Fin n`), and two vertices are adjacent iff they do not form an opposite pair
`{i, j} = {k, l}`. -/
def pureCommGraph (n : ℕ) : SimpleGraph (DistinctPair n) where
  Adj u v := (u.fst ≠ v.fst ∨ u.snd ≠ v.snd) ∧ (u.fst ≠ v.snd ∨ u.snd ≠ v.fst)
  symm := ⟨fun _ _ h ↦ ⟨h.1.imp Ne.symm Ne.symm, h.2.symm.imp Ne.symm Ne.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.elim (fun h1 ↦ h1 rfl) (fun h2 ↦ h2 rfl)⟩

/-- Two distinct pairs `(i, j)` and `(k, l)` are adjacent in `pureCommGraph n` iff they do not
form an opposite pair `{i, j} = {k, l}`. -/
theorem pureCommGraph_adj {n : ℕ} (u v : DistinctPair n) :
    (pureCommGraph n).Adj u v ↔
      (u.fst ≠ v.fst ∨ u.snd ≠ v.snd) ∧ (u.fst ≠ v.snd ∨ u.snd ≠ v.fst) :=
  Iff.rfl

/-- Adjacency in `pureCommGraph n` is decidable. -/
instance instDecidableRelPureCommGraphAdj (n : ℕ) : DecidableRel (pureCommGraph n).Adj :=
  fun u v ↦ by rw [pureCommGraph_adj]; infer_instance

private lemma commute_pureProdGen_of_adj {n : ℕ}
    {u v : DistinctPair n} (hadj : (pureCommGraph n).Adj u v) :
    Commute (pureProdGen u.fst u.snd u.ne) (pureProdGen v.fst v.snd v.ne) :=
  commute_pureProdGen_of_ne u.ne v.ne ((pureCommGraph_adj u v).mp hadj).1
    ((pureCommGraph_adj u v).mp hadj).2

private noncomputable def raagToPureProd (n : ℕ) :
    (pureCommGraph n).RightAngledArtinGroup →* PureProd n :=
  (pureCommGraph n).raagLift (fun u ↦ pureProdGen u.fst u.snd u.ne) commute_pureProdGen_of_adj

private lemma raagToPureProd_raagGen {n : ℕ} (u : DistinctPair n) :
    raagToPureProd n ((pureCommGraph n).raagGen u) = pureProdGen u.fst u.snd u.ne :=
  (pureCommGraph n).raagLift_raagGen _ _ u

private noncomputable def factorToRaag {n : ℕ} (p : OrderedPair n) :
    FreeGroup Bool →* (pureCommGraph n).RightAngledArtinGroup :=
  FreeGroup.lift fun b ↦
    if b then (pureCommGraph n).raagGen ⟨p.snd, p.fst, ne_of_gt p.lt⟩
    else (pureCommGraph n).raagGen ⟨p.fst, p.snd, ne_of_lt p.lt⟩

private lemma factorToRaag_commute {n : ℕ} {p q : OrderedPair n} (hpq : p ≠ q)
    (x y : FreeGroup Bool) : Commute (factorToRaag p x) (factorToRaag q y) := by
  refine freeGroup_commute_of_gen (fun b₁ b₂ ↦ ?_) x y
  have hrev_ne : p.fst ≠ q.snd ∨ p.snd ≠ q.fst := by
    by_contra h; push Not at h; have := p.lt; have := q.lt; omega
  have hrev_ne' : p.snd ≠ q.fst ∨ p.fst ≠ q.snd := hrev_ne.symm
  cases b₁ <;> cases b₂ <;> simp only [factorToRaag, FreeGroup.lift_apply_of, Bool.false_eq_true,
    ↓reduceIte]
  · exact (pureCommGraph n).commute_raagGen_of_adj
      ((pureCommGraph_adj _ _).mpr
        ⟨by by_contra h; push Not at h; exact hpq (OrderedPair.ext h.1 h.2), hrev_ne⟩)
  · exact (pureCommGraph n).commute_raagGen_of_adj
      ((pureCommGraph_adj _ _).mpr
        ⟨hrev_ne, by by_contra h; push Not at h; exact hpq (OrderedPair.ext h.1 h.2)⟩)
  · exact (pureCommGraph n).commute_raagGen_of_adj
      ((pureCommGraph_adj _ _).mpr
        ⟨hrev_ne', by by_contra h; push Not at h; exact hpq (OrderedPair.ext h.2 h.1)⟩)
  · exact (pureCommGraph n).commute_raagGen_of_adj
      ((pureCommGraph_adj _ _).mpr
        ⟨by by_contra h; push Not at h; exact hpq (OrderedPair.ext h.2 h.1), hrev_ne'⟩)

private noncomputable def pureProdToRaag (n : ℕ) :
    PureProd n →* (pureCommGraph n).RightAngledArtinGroup where
  toFun f := Finset.univ.noncommProd (fun p : OrderedPair n ↦ factorToRaag p (f p))
    (fun _ _ _ _ hne ↦ factorToRaag_commute hne _ _)
  map_one' := by
    change Finset.univ.noncommProd (fun p : OrderedPair n ↦ factorToRaag p 1) _ = 1
    rw [Finset.noncommProd_eq_pow_card Finset.univ (fun p : OrderedPair n ↦ factorToRaag p 1)
      (fun _ _ _ _ hne ↦ factorToRaag_commute hne 1 1) 1 (fun p _ ↦ map_one (factorToRaag p)),
      one_pow]
  map_mul' f g := by
    change Finset.univ.noncommProd (fun p : OrderedPair n ↦ factorToRaag p (f p * g p)) _ = _
    have hcongr : Finset.univ.noncommProd (fun p : OrderedPair n ↦ factorToRaag p (f p * g p))
          (fun _ _ _ _ hne ↦ factorToRaag_commute hne _ _) =
        Finset.univ.noncommProd (fun p ↦ factorToRaag p (f p) * factorToRaag p (g p))
          (Finset.noncommProd_mul_distrib_aux
            (fun _ _ _ _ hne ↦ factorToRaag_commute hne _ _)
            (fun _ _ _ _ hne ↦ factorToRaag_commute hne _ _)
            (fun _ _ _ _ hne ↦ factorToRaag_commute hne _ _)) :=
      Finset.noncommProd_congr rfl (fun p _ ↦ map_mul (factorToRaag p) (f p) (g p)) _
    rw [hcongr]
    exact Finset.noncommProd_mul_distrib (fun p : OrderedPair n ↦ factorToRaag p (f p))
      (fun p : OrderedPair n ↦ factorToRaag p (g p))
      (fun _ _ _ _ hne ↦ factorToRaag_commute hne _ _)
      (fun _ _ _ _ hne ↦ factorToRaag_commute hne _ _)
      (fun _ _ _ _ hne ↦ factorToRaag_commute hne _ _)

private lemma pureProdToRaag_mulSingle {n : ℕ} (p : OrderedPair n) (w : FreeGroup Bool) :
    pureProdToRaag n (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w) =
      factorToRaag p w := by
  have h1 : pureProdToRaag n (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w) =
      Finset.univ.noncommProd (fun q : OrderedPair n ↦
        factorToRaag q (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w q))
        (fun _ _ _ _ hne ↦ factorToRaag_commute hne _ _) := rfl
  rw [h1]
  have h2 := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ p)
    (fun q : OrderedPair n ↦
      factorToRaag q (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w q))
    (fun _ _ _ _ hne ↦ factorToRaag_commute hne _ _)
  rw [← h2, Pi.mulSingle_eq_same]
  have hzero : (Finset.univ.erase p).noncommProd
      (fun q : OrderedPair n ↦
        factorToRaag q (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w q))
      (fun _ _ _ _ hxy ↦ factorToRaag_commute hxy _ _) = 1 := by
    rw [Finset.noncommProd_eq_pow_card (Finset.univ.erase p)
        (fun q : OrderedPair n ↦
          factorToRaag q (Pi.mulSingle (M := fun _ : OrderedPair n ↦ FreeGroup Bool) p w q))
        (fun _ _ _ _ hxy ↦ factorToRaag_commute hxy _ _) 1
        (fun q hq ↦ by
          rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hq) (M := fun _ ↦ FreeGroup Bool),
            map_one]),
      one_pow]
  rw [hzero, mul_one]

/-- Bardakov–Bellingeri–Damiani RAAG isomorphism: `pureSubgroup n` is isomorphic to the
right-angled Artin group of `pureCommGraph n`, sending `lambda i j hij` to `raagGen ⟨i, j, hij⟩`.
-/
noncomputable def pureEquivRAAG (n : ℕ) :
    pureSubgroup n ≃* (pureCommGraph n).RightAngledArtinGroup :=
  (pureEquivDirectProd n).trans <|
    MonoidHom.toMulEquiv (pureProdToRaag n) (raagToPureProd n)
      (MonoidHom.pi_ext fun p w ↦ by
        induction w using FreeGroup.induction_on with
        | one => simp
        | of b =>
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, pureProdToRaag_mulSingle,
            factorToRaag, FreeGroup.lift_apply_of]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, raagToPureProd_raagGen]
            exact pureProdGen_of_lt p.lt
          · simp only [↓reduceIte, raagToPureProd_raagGen]
            exact pureProdGen_of_gt p.lt
        | inv_of b _ =>
          rw [mulSingle_inv_fg p (FreeGroup.of b), map_inv, map_inv]
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, pureProdToRaag_mulSingle,
            factorToRaag, FreeGroup.lift_apply_of]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, raagToPureProd_raagGen]
            exact congrArg Inv.inv (pureProdGen_of_lt p.lt)
          · simp only [↓reduceIte, raagToPureProd_raagGen]
            exact congrArg Inv.inv (pureProdGen_of_gt p.lt)
        | mul u v ihu ihv =>
          rw [mulSingle_mul_fg p u v, map_mul, map_mul, ihu, ihv])
      ((pureCommGraph n).raag_hom_ext fun u ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, raagToPureProd_raagGen]
        by_cases hlt : u.fst < u.snd
        · rw [pureProdGen_of_lt hlt, pureProdToRaag_mulSingle]
          simp [factorToRaag]
        · have hgt : u.snd < u.fst := lt_of_le_of_ne (not_lt.mp hlt) u.ne.symm
          rw [pureProdGen_of_gt hgt, pureProdToRaag_mulSingle]
          simp [factorToRaag])

/-- Evaluating `pureEquivRAAG n` on `⟨lambda i j hij, _⟩` gives the standard RAAG generator. -/
@[simp, grind =] theorem pureEquivRAAG_lambda {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    pureEquivRAAG n ⟨lambda i j hij, lambda_mem_pureSubgroup i j hij⟩ =
      (pureCommGraph n).raagGen ⟨i, j, hij⟩ := by
  change pureProdToRaag n (pureEquivDirectProd n ⟨lambda i j hij, _⟩) = _
  rw [pureEquivDirectProd_lambda]
  by_cases hlt : i < j
  · rw [pureProdGen_of_lt hlt, pureProdToRaag_mulSingle]; simp [factorToRaag]
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
    rw [pureProdGen_of_gt hji, pureProdToRaag_mulSingle]; simp [factorToRaag]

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

/-- Evaluation of `permConjAct n` coerced to `UnrestrictedVirtualBraidGroup n`. -/
@[simp, grind =] theorem coe_permConjAct_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : pureSubgroup n) :
    (permConjAct n π p : UnrestrictedVirtualBraidGroup n) =
      ofPerm n π * p.1 * (ofPerm n π)⁻¹ := (rfl)

/-- Canonical semidirect product isomorphism
$UVB_n \simeq UVP_n \rtimes \mathfrak{S}_n$ (Bardakov–Bellingeri–Damiani). -/
noncomputable def semidirectEquiv (n : ℕ) :
    UnrestrictedVirtualBraidGroup n ≃* pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n) where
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
@[simp, grind =] theorem semidirectEquiv_apply {n : ℕ} (w : UnrestrictedVirtualBraidGroup n) :
    semidirectEquiv n w = ⟨⟨w * (ofPerm n (permHom n w))⁻¹, by simp⟩, permHom n w⟩ :=
  SemidirectProduct.ext (Subtype.ext (rfl)) (rfl)

/-- Inverse evaluation of `semidirectEquiv n`. -/
@[simp, grind =] theorem semidirectEquiv_symm_apply {n : ℕ}
    (x : pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n)) :
    (semidirectEquiv n).symm x = x.left.1 * ofPerm n x.right := (rfl)

/-- For every `n ≥ 3`, the canonical quotient `ofWelded n : WB_n →* UVB_n` is not injective. -/
theorem not_injective_ofWelded_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Injective (ofWelded n) := by
  intro hinj
  apply WeldedBraidGroup.not_uc_rel_of_three_le hn
  apply hinj
  simp only [map_mul, ofWelded_rho, ofWelded_sigma]
  exact uc_rel (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl

/-- For every `n ≥ 3`, the canonical homomorphism `ofBraid n : B_n →* UVB_n` is not injective
(the pure braid commutator $[\sigma_0^2, \sigma_1^2]$ lies in $\ker(\eta)$). -/
theorem not_injective_ofBraid_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Injective (ofBraid n) := by
  intro hinj
  have hsq : ∀ i : Fin (n - 1),
      sigma i ^ 2 = (lambda ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.ne_of_val_ne (by simp)))⁻¹ *
        (lambda ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ (Fin.ne_of_val_ne (by simp)))⁻¹ := fun i ↦ by
    rw [lambda_adjacent_lt i, lambda_adjacent_gt i, mul_inv_rev, mul_inv_rev, inv_inv,
      rho_inv, pow_two]
    calc sigma i * sigma i = sigma i * (rho i * rho i) * sigma i := by rw [rho_mul_self, mul_one]
      _ = (sigma i * rho i) * (rho i * sigma i) := by group
  have hcomm_uvb : Commute (ofBraid n (TauCeti.BraidGroup.sigma ⟨0, by omega⟩ ^ 2))
      (ofBraid n (TauCeti.BraidGroup.sigma ⟨1, by omega⟩ ^ 2)) := by
    rw [map_pow, map_pow, ofBraid_sigma, ofBraid_sigma, hsq, hsq]
    have h01_12 : Commute
        (lambda (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp)))⁻¹
        (lambda (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ (Fin.ne_of_val_ne (by simp)))⁻¹ :=
      (commute_lambda_of_ne _ _ (Or.inl (Fin.ne_of_val_ne (by simp)))
        (Or.inl (Fin.ne_of_val_ne (by simp)))).inv_left.inv_right
    have h01_21 : Commute
        (lambda (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp)))⁻¹
        (lambda (⟨2, by omega⟩ : Fin n) ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp)))⁻¹ :=
      (commute_lambda_of_ne _ _ (Or.inl (Fin.ne_of_val_ne (by simp)))
        (Or.inr (Fin.ne_of_val_ne (by simp)))).inv_left.inv_right
    have h10_12 : Commute
        (lambda (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ (Fin.ne_of_val_ne (by simp)))⁻¹
        (lambda (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ (Fin.ne_of_val_ne (by simp)))⁻¹ :=
      (commute_lambda_of_ne _ _ (Or.inr (Fin.ne_of_val_ne (by simp)))
        (Or.inl (Fin.ne_of_val_ne (by simp)))).inv_left.inv_right
    have h10_21 : Commute
        (lambda (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ (Fin.ne_of_val_ne (by simp)))⁻¹
        (lambda (⟨2, by omega⟩ : Fin n) ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp)))⁻¹ :=
      (commute_lambda_of_ne _ _ (Or.inl (Fin.ne_of_val_ne (by simp)))
        (Or.inr (Fin.ne_of_val_ne (by simp)))).inv_left.inv_right
    exact (h01_12.mul_right h01_21).mul_left (h10_12.mul_right h10_21)
  have hcomm_bn : Commute (TauCeti.BraidGroup.sigma (n := n) ⟨0, by omega⟩ ^ 2)
      (TauCeti.BraidGroup.sigma (n := n) ⟨1, by omega⟩ ^ 2) := by
    rw [commute_iff_eq]; apply hinj
    rw [map_mul, map_mul]
    exact hcomm_uvb.eq
  have h3_comm : Commute (TauCeti.BraidGroup.sigma (n := 3) ⟨0, by decide⟩ ^ 2)
      (TauCeti.BraidGroup.sigma (n := 3) ⟨1, by decide⟩ ^ 2) := by
    have hincl : ∀ m : ℕ, 3 ≤ m →
        ∃ f : TauCeti.BraidGroup 3 →* TauCeti.BraidGroup m,
          Function.Injective f ∧
          ∀ hm' : 3 ≤ m,
            f (TauCeti.BraidGroup.sigma ⟨0, by decide⟩) = TauCeti.BraidGroup.sigma ⟨0, by omega⟩ ∧
            f (TauCeti.BraidGroup.sigma ⟨1, by decide⟩) =
              TauCeti.BraidGroup.sigma ⟨1, by omega⟩ := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 2
        · subst hk
          exact ⟨MonoidHom.id _, Function.injective_id, fun _ ↦ ⟨rfl, rfl⟩⟩
        · obtain ⟨f, hf, h01⟩ := ih (by omega)
          refine ⟨(TauCeti.BraidGroup.castSuccHom k).comp f,
            (TauCeti.BraidGroup.castSuccHom_injective k).comp hf, fun hm' ↦ ?_⟩
          obtain ⟨h0, h1⟩ := h01 (by omega)
          exact ⟨by rw [MonoidHom.comp_apply, h0, TauCeti.BraidGroup.castSuccHom_sigma],
            by rw [MonoidHom.comp_apply, h1, TauCeti.BraidGroup.castSuccHom_sigma]⟩
    obtain ⟨f, hf, h01⟩ := hincl n hn
    obtain ⟨h0, h1⟩ := h01 hn
    rw [commute_iff_eq]; apply hf
    rw [map_mul, map_mul, map_pow, map_pow, h0, h1]
    exact hcomm_bn.eq
  exact TauCeti.BraidGroup.commutator_sigma_sq_ne_one
    (commutatorElement_eq_one_iff_commute.mpr h3_comm)

end StructureDecompositions

end UnrestrictedVirtualBraidGroup

end Group

/-! ### 2. Involutive-Swap Word Factorization in Free Groups -/

open FreeGroup

namespace FreeGroup

section InvolutiveSwap

private lemma toWord_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : FreeGroup α) :
    (FreeGroup.map f w).toWord = w.toWord.map (fun p ↦ (f p.1, p.2)) := by
  have hred : FreeGroup.IsReduced (w.toWord.map (fun p ↦ (f p.1, p.2))) := by
    rw [FreeGroup.IsReduced, List.isChain_map]
    exact isReduced_toWord.imp fun {x y} hxy heq ↦ hxy (hf heq)
  rw [← mk_toWord (x := w), FreeGroup.map.mk, toWord_mk, hred.reduce_eq]
  simp only [toWord_mk, isReduced_toWord.reduce_eq]

/-- For any involutive permutation `τ` on `α` (`∀ a, τ (τ a) = a`), if `w : FreeGroup α`
satisfies `w * FreeGroup.map τ w = 1`, then there exists `u : FreeGroup α` with
`w = u * (FreeGroup.map τ u)⁻¹`. -/
theorem exists_eq_mul_inv_map_of_mul_map_eq_one {α : Type*} {τ : α → α}
    (hτ : Function.Involutive τ) {w : FreeGroup α} (hw : w * FreeGroup.map τ w = 1) :
    ∃ u : FreeGroup α, w = u * (FreeGroup.map τ u)⁻¹ := by
  classical
  have haux : ∀ k : ℕ, ∀ w : FreeGroup α, w.toWord.length ≤ k →
      w * FreeGroup.map τ w = 1 → ∃ u : FreeGroup α, w = u * (FreeGroup.map τ u)⁻¹ := by
    intro k
    induction k with
    | zero =>
      intro w hlen _
      have hnil : w.toWord = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      exact ⟨1, by rw [toWord_eq_nil_iff.mp hnil, (FreeGroup.map τ).map_one, inv_one, mul_one]⟩
    | succ k ih =>
      intro w hlen hw
      cases hL : w.toWord with
      | nil =>
        exact ⟨1, by rw [toWord_eq_nil_iff.mp hL, (FreeGroup.map τ).map_one, inv_one, mul_one]⟩
      | cons hd tl =>
        have hw_eq : w = (FreeGroup.map τ w)⁻¹ := eq_inv_of_mul_eq_one_left hw
        have hword : w.toWord = invRev (w.toWord.map (fun p ↦ (τ p.1, p.2))) := by
          conv_lhs => rw [hw_eq]
          rw [toWord_inv, toWord_map_of_injective hτ.injective]
        cases hrev : tl.reverse with
        | nil =>
          have htl : tl = [] := List.reverse_eq_nil_iff.mp hrev
          rw [hL, htl] at hword
          simp only [List.map_cons, List.map_nil, invRev, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons.injEq, and_true] at hword
          have h2 : hd.2 = !hd.2 := congrArg Prod.snd hword
          cases hb : hd.2 <;> simp [hb] at h2
        | cons last midRev =>
          have htl : tl = midRev.reverse ++ [last] := by
            have := congrArg List.reverse hrev
            simpa using this
          rw [hL, htl] at hword
          have hlast : last = (τ hd.1, !hd.2) := by
            have hcons := hword
            simp only [List.map_cons, List.map_append, invRev,
              List.reverse_cons, List.reverse_append, List.append_assoc,
              List.singleton_append] at hcons
            have h1 : hd = (τ last.1, !last.2) := (List.cons.inj hcons).1
            rw [h1, hτ last.1, Bool.not_not]
          let g : FreeGroup α := mk [hd]
          let w' : FreeGroup α := mk midRev.reverse
          have hmap_g_inv : (FreeGroup.map τ g)⁻¹ = mk [last] := by
            simp only [g, FreeGroup.map.mk, List.map_singleton, inv_mk, invRev,
              List.reverse_singleton, hlast]
          have hw_split : w = g * w' * (FreeGroup.map τ g)⁻¹ := by
            rw [← mk_toWord (x := w), hL, htl, hmap_g_inv]
            change mk ([hd] ++ midRev.reverse ++ [last]) = mk [hd] * mk midRev.reverse * mk [last]
            rw [mul_mk, mul_mk]
          have hlen' : w'.toWord.length ≤ k := by
            have h1 : w'.toWord.length ≤ midRev.reverse.length := norm_mk_le
            have h2 : w.toWord.length = midRev.reverse.length + 2 := by
              rw [hL, htl, List.length_cons, List.length_append, List.length_singleton]
            omega
          have hw'_eq : w' * FreeGroup.map τ w' = 1 := by
            have h1 : w' = g⁻¹ * w * FreeGroup.map τ g := by rw [hw_split]; group
            have h2 : FreeGroup.map τ (FreeGroup.map τ g) = g := by
              have hcomp := FreeGroup.map.comp (f := τ) (g := τ) g
              have hid : τ ∘ τ = id := funext hτ
              simpa [hid, FreeGroup.map.id] using hcomp
            calc w' * FreeGroup.map τ w'
                = (g⁻¹ * w * FreeGroup.map τ g) *
                    (FreeGroup.map τ g⁻¹ * FreeGroup.map τ w *
                      FreeGroup.map τ (FreeGroup.map τ g)) := by
                  rw [h1, (FreeGroup.map τ).map_mul, (FreeGroup.map τ).map_mul]
              _ = g⁻¹ * (w * FreeGroup.map τ w) * g := by
                  rw [(FreeGroup.map τ).map_inv, h2]; group
              _ = 1 := by rw [hw, mul_one, inv_mul_cancel]
          obtain ⟨u', hu'⟩ := ih w' hlen' hw'_eq
          refine ⟨g * u', ?_⟩
          rw [hw_split, hu', (FreeGroup.map τ).map_mul, mul_inv_rev]; group
  exact haux w.toWord.length w le_rfl hw

/-- In `FreeGroup Bool`, if `w * FreeGroup.map Bool.not w = 1`, then there exists
`u : FreeGroup Bool` such that `w = u * (FreeGroup.map Bool.not u)⁻¹`. -/
theorem exists_eq_mul_swap_inv {w : FreeGroup Bool}
    (hw : w * FreeGroup.map Bool.not w = 1) :
    ∃ u : FreeGroup Bool, w = u * (FreeGroup.map Bool.not u)⁻¹ :=
  exists_eq_mul_inv_map_of_mul_map_eq_one Bool.not_not hw

end InvolutiveSwap

end FreeGroup

end PaperLib
