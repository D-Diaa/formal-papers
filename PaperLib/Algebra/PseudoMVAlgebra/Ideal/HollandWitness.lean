module

public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Normal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Simple
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection

/-!
# Dvurečenskij–Holland Phenomenon: Disjointness of Maximal and Normal Ideals

This module formalizes item (4) of `\label{thm:pseudo-mv-normal-ideals}`: whereas every nontrivial
commutative pseudo MV-algebra (and hence every nontrivial Chang `MVAlgebra`) admits at least one
normal maximal ideal ($\mathcal{M}(A) \cap \mathcal{N}(A) \ne \emptyset$), there exists a
nontrivial Georgescu–Iorgulescu pseudo MV-algebra `M` whose maximal ideals and normal ideals are
completely disjoint ($\mathcal{M}(M) \cap \mathcal{N}(M) = \emptyset$).

We realize `M` explicitly as the unit-interval pseudo MV-algebra
`PseudoMVAlgebra.HollandUnitInterval` of the lattice-ordered group `PeriodicOrderAutR` of
`1`-periodic order-automorphisms of `ℝ` with central strong order unit `u(x) = x + 1`:
1. `HollandUnitInterval` is nontrivial (`u ≠ 0`) and non-commutative (witnessed by a
   piecewise-linear `1`-periodic bump and the half-shift `x ↦ x + 1/2`).
2. Every nonzero normal ideal of `HollandUnitInterval` equals `⊤`
   ($\mathcal{N}(M) = \{\bot, \top\}$) via bounded shift conjugation directly inside
   `HollandUnitInterval`.
3. Consequently, if $I \in \mathcal{M}(M) \cap \mathcal{N}(M)$, properness forces $I = \bot$, so
   `HollandUnitInterval` would be simple and hence commutative by Hölder's theorem
   (`PseudoMVAlgebra.IsSimplePseudoMV.add_comm`), a contradiction.

## Main declarations

- `PseudoMVAlgebra.maximalIdeals_inter_normalIdeals_nonempty_of_add_comm`,
  `MVAlgebra.maximalIdeals_inter_normalIdeals_nonempty`: nonemptiness of
  $\mathcal{M}(A) \cap \mathcal{N}(A)$ for every nontrivial commutative pseudo MV-algebra /
  `MVAlgebra`.
- `PeriodicOrderAutR`, `PseudoMVAlgebra.HollandUnitInterval`: the $\ell$-group of `1`-periodic
  order-automorphisms of `ℝ` and its unit-interval pseudo MV-algebra $\Gamma(G, u)$.
- `PseudoMVAlgebra.HollandUnitInterval.not_add_comm`,
  `PseudoMVAlgebra.HollandUnitInterval.eq_bot_or_eq_top_of_isNormal`,
  `PseudoMVAlgebra.HollandUnitInterval.maximalIdeals_inter_normalIdeals_eq_empty`,
  `PseudoMVAlgebra.exists_nontrivial_maximalIdeals_inter_normalIdeals_eq_empty`:
  non-commutativity, normal-simplicity, and the Dvurečenskij–Holland theorem
  $\mathcal{M}(M) \cap \mathcal{N}(M) = \emptyset$.
-/

@[expose] public section

section CommutativeNonemptiness

/-- In every nontrivial commutative pseudo MV-algebra `M`, the intersection
$\mathcal{M}(M) \cap \mathcal{N}(M)$ of maximal ideals and normal ideals is nonempty. -/
theorem PseudoMVAlgebra.maximalIdeals_inter_normalIdeals_nonempty_of_add_comm
    {M : Type*} [PseudoMVAlgebra M] [Nontrivial M] (hcomm : ∀ x y : M, x + y = y + x) :
    (maximalIdeals M ∩ normalIdeals M).Nonempty := by
  obtain ⟨I, hI⟩ := maximalIdeals_nonempty M
  exact ⟨I, hI, PseudoMVIdeal.isNormal_of_add_comm hcomm I⟩

/-- In every nontrivial commutative Chang `MVAlgebra A`, the intersection
$\mathcal{M}(A) \cap \mathcal{N}(A)$ of maximal ideals and normal ideals is nonempty. -/
theorem MVAlgebra.maximalIdeals_inter_normalIdeals_nonempty
    (A : Type*) [MVAlgebra A] [Nontrivial A] :
    (@PseudoMVAlgebra.maximalIdeals A (MVAlgebra.toPseudoMVAlgebra A) ∩
      @PseudoMVAlgebra.normalIdeals A (MVAlgebra.toPseudoMVAlgebra A)).Nonempty :=
  @PseudoMVAlgebra.maximalIdeals_inter_normalIdeals_nonempty_of_add_comm A
    (MVAlgebra.toPseudoMVAlgebra A) ‹Nontrivial A› MVAlgebra.mvAdd_comm

end CommutativeNonemptiness

section PeriodicOrderAutomorphisms

/-- Group of `1`-periodic order-automorphisms of `ℝ` ($\varphi(x + 1) = \varphi(x) + 1$), written
additively with composition $(f + g)(x) = f(g(x))$ and pointwise lattice operations. -/
structure PeriodicOrderAutR : Type where
  /-- Underlying order-automorphism `ℝ ≃o ℝ`. -/
  toOrderIso : ℝ ≃o ℝ
  /-- Unit-translation equivariance $\varphi(x + 1) = \varphi(x) + 1$. -/
  map_add_one' : ∀ x : ℝ, toOrderIso (x + 1) = toOrderIso x + 1

namespace PeriodicOrderAutR

/-- `FunLike` coercion of `PeriodicOrderAutR` to functions `ℝ → ℝ`. -/
instance instFunLike : FunLike PeriodicOrderAutR ℝ ℝ where
  coe f := f.toOrderIso
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

/-- Extensionality for `PeriodicOrderAutR` by pointwise equality on `ℝ`. -/
@[ext]
lemma ext {f g : PeriodicOrderAutR} (h : ∀ x : ℝ, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `PeriodicOrderAutR.mk e h` agrees with `e`. -/
@[simp, grind =]
lemma mk_apply (e : ℝ ≃o ℝ) (h : ∀ x : ℝ, e (x + 1) = e x + 1) (x : ℝ) :
    (mk e h) x = e x := rfl

/-- Unit-translation equivariance `f (x + 1) = f x + 1`. -/
lemma map_add_one (f : PeriodicOrderAutR) (x : ℝ) : f (x + 1) = f x + 1 :=
  f.map_add_one' x

/-- Every `PeriodicOrderAutR` is monotone on `ℝ`. -/
lemma monotone (f : PeriodicOrderAutR) : Monotone f := f.toOrderIso.monotone

/-- Order-preservation equivalence `f x ≤ f y ↔ x ≤ y` for `PeriodicOrderAutR`. -/
lemma map_le_map_iff (f : PeriodicOrderAutR) {x y : ℝ} : f x ≤ f y ↔ x ≤ y :=
  f.toOrderIso.le_iff_le

/-- Integer-translation equivariance $\varphi(x + m) = \varphi(x) + m$ for all
$m \in \mathbb{Z}$. -/
theorem map_add_intCast (f : PeriodicOrderAutR) (x : ℝ) (m : ℤ) :
    f (x + (m : ℝ)) = f x + (m : ℝ) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : x + (((k : ℤ) + 1 : ℤ) : ℝ) = (x + ((k : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [h1, f.map_add_one, ih]
    push_cast
    ring
  | pred k ih =>
    have hsub : f (x + ((- (k : ℤ) - 1 : ℤ) : ℝ)) + 1 =
        f ((x + ((- (k : ℤ) - 1 : ℤ) : ℝ)) + 1) := (f.map_add_one _).symm
    have harg : (x + ((- (k : ℤ) - 1 : ℤ) : ℝ)) + 1 = x + ((- (k : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [harg, ih] at hsub
    have hrhs : ((- (k : ℤ) - 1 : ℤ) : ℝ) = ((- (k : ℤ) : ℤ) : ℝ) - 1 := by push_cast; ring
    linarith

/-- The inverse order-isomorphism of `f : PeriodicOrderAutR` is also `1`-periodic. -/
lemma symm_map_add_one (f : PeriodicOrderAutR) (y : ℝ) :
    f.toOrderIso.symm (y + 1) = f.toOrderIso.symm y + 1 := by
  apply f.toOrderIso.injective
  change f (f.toOrderIso.symm (y + 1)) = f (f.toOrderIso.symm y + 1)
  rw [f.map_add_one]
  exact (f.toOrderIso.apply_symm_apply (y + 1)).trans
    (congr_arg (· + 1) (f.toOrderIso.apply_symm_apply y).symm)

/-- Identity map `x ↦ x` as `0` in `PeriodicOrderAutR`. -/
instance : Zero PeriodicOrderAutR :=
  ⟨⟨OrderIso.refl ℝ, fun _ ↦ rfl⟩⟩

/-- Composition `(f + g) x = f (g x)` in `PeriodicOrderAutR`. -/
instance : Add PeriodicOrderAutR :=
  ⟨fun f g ↦ ⟨g.toOrderIso.trans f.toOrderIso, fun x ↦ by
    change f (g (x + 1)) = f (g x) + 1
    rw [g.map_add_one, f.map_add_one]⟩⟩

/-- Inverse order-automorphism `-f` in `PeriodicOrderAutR`. -/
instance : Neg PeriodicOrderAutR :=
  ⟨fun f ↦ ⟨f.toOrderIso.symm, f.symm_map_add_one⟩⟩

/-- Group subtraction `f - g = f + (-g)` in `PeriodicOrderAutR`. -/
instance : Sub PeriodicOrderAutR :=
  ⟨fun f g ↦ f + -g⟩

/-- Evaluation of the identity element `0 : PeriodicOrderAutR`. -/
@[simp, grind =] lemma zero_apply (x : ℝ) : (0 : PeriodicOrderAutR) x = x := rfl

/-- Evaluation of the group sum `(f + g) x = f (g x)` in `PeriodicOrderAutR`. -/
@[simp, grind =] lemma add_apply (f g : PeriodicOrderAutR) (x : ℝ) : (f + g) x = f (g x) := rfl

/-- Evaluation of the group inverse `(-f) x = f.toOrderIso.symm x` in `PeriodicOrderAutR`. -/
@[simp, grind =] lemma neg_apply (f : PeriodicOrderAutR) (x : ℝ) :
    (-f) x = f.toOrderIso.symm x := rfl

/-- Evaluation of the group difference `(f - g) x = f (g.toOrderIso.symm x)`. -/
@[simp, grind =] lemma sub_apply (f g : PeriodicOrderAutR) (x : ℝ) :
    (f - g) x = f (g.toOrderIso.symm x) := rfl

/-- Right inverse identity `f ((-f) x) = x` in `PeriodicOrderAutR`. -/
lemma apply_neg_apply (f : PeriodicOrderAutR) (x : ℝ) : f ((-f) x) = x :=
  f.toOrderIso.apply_symm_apply x

/-- Left inverse identity `(-f) (f x) = x` in `PeriodicOrderAutR`. -/
lemma neg_apply_apply (f : PeriodicOrderAutR) (x : ℝ) : (-f) (f x) = x :=
  f.toOrderIso.symm_apply_apply x

/-- Additive group structure on `PeriodicOrderAutR`. -/
instance : AddGroup PeriodicOrderAutR where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  add_assoc _ _ _ := ext fun _ ↦ rfl
  zero_add _ := ext fun _ ↦ rfl
  add_zero _ := ext fun _ ↦ rfl
  neg_add_cancel f := ext f.neg_apply_apply
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

/-- Pointwise maximum of two `PeriodicOrderAutR` elements is strictly monotone. -/
lemma sup_strictMono (f g : PeriodicOrderAutR) :
    StrictMono (fun x : ℝ ↦ max (f x) (g x)) := fun x y hxy ↦ by
  rw [max_lt_iff]
  exact ⟨(f.toOrderIso.lt_iff_lt.mpr hxy).trans_le (le_max_left _ _),
         (g.toOrderIso.lt_iff_lt.mpr hxy).trans_le (le_max_right _ _)⟩

/-- Pointwise minimum of two `PeriodicOrderAutR` elements is strictly monotone. -/
lemma inf_strictMono (f g : PeriodicOrderAutR) :
    StrictMono (fun x : ℝ ↦ min (f x) (g x)) := fun x y hxy ↦ by
  rw [lt_min_iff]
  exact ⟨(min_le_left _ _).trans_lt (f.toOrderIso.lt_iff_lt.mpr hxy),
         (min_le_right _ _).trans_lt (g.toOrderIso.lt_iff_lt.mpr hxy)⟩

/-- Pointwise lattice structure on `PeriodicOrderAutR` (`(f ⊔ g) x = max (f x) (g x)` and
`(f ⊓ g) x = min (f x) (g x)`, with inverse `(f ⊔ g)⁻¹ = (-f) ⊓ (-g)`). -/
noncomputable instance : Lattice PeriodicOrderAutR where
  le f g := ∀ x : ℝ, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)
  sup f g :=
    { toOrderIso :=
        { toFun x := max (f x) (g x)
          invFun y := min ((-f) y) ((-g) y)
          left_inv x := by
            dsimp only
            refine le_antisymm ?_ (le_min
              (by simpa only [f.neg_apply_apply] using (-f).monotone (le_max_left (f x) (g x)))
              (by simpa only [g.neg_apply_apply] using (-g).monotone (le_max_right (f x) (g x))))
            rcases le_total (f x) (g x) with h | h
            · exact (min_le_right _ _).trans_eq (by rw [max_eq_right h, g.neg_apply_apply])
            · exact (min_le_left _ _).trans_eq (by rw [max_eq_left h, f.neg_apply_apply])
          right_inv y := by
            dsimp only
            refine le_antisymm (max_le
              (by simpa only [f.apply_neg_apply] using f.monotone (min_le_left ((-f) y) ((-g) y)))
              (by simpa only [g.apply_neg_apply] using
                g.monotone (min_le_right ((-f) y) ((-g) y)))) ?_
            rcases le_total ((-f) y) ((-g) y) with h | h
            · exact (le_of_eq (by rw [min_eq_left h, f.apply_neg_apply])).trans (le_max_left _ _)
            · exact (le_of_eq (by rw [min_eq_right h, g.apply_neg_apply])).trans
                (le_max_right _ _)
          map_rel_iff' {x y} := (sup_strictMono f g).le_iff_le }
      map_add_one' x := by
        change max (f (x + 1)) (g (x + 1)) = max (f x) (g x) + 1
        rw [f.map_add_one, g.map_add_one, max_add_add_right] }
  le_sup_left f g x := le_max_left (f x) (g x)
  le_sup_right f g x := le_max_right (f x) (g x)
  sup_le _ _ _ h₁ h₂ x := max_le (h₁ x) (h₂ x)
  inf f g :=
    { toOrderIso :=
        { toFun x := min (f x) (g x)
          invFun y := max ((-f) y) ((-g) y)
          left_inv x := by
            dsimp only
            refine le_antisymm (max_le
              (by simpa only [f.neg_apply_apply] using (-f).monotone (min_le_left (f x) (g x)))
              (by simpa only [g.neg_apply_apply] using (-g).monotone (min_le_right (f x) (g x)))) ?_
            rcases le_total (f x) (g x) with h | h
            · exact (le_of_eq (by rw [min_eq_left h, f.neg_apply_apply])).trans (le_max_left _ _)
            · exact (le_of_eq (by rw [min_eq_right h, g.neg_apply_apply])).trans (le_max_right _ _)
          right_inv y := by
            dsimp only
            refine le_antisymm ?_ (le_min
              (by simpa only [f.apply_neg_apply] using f.monotone (le_max_left ((-f) y) ((-g) y)))
              (by simpa only [g.apply_neg_apply] using
                g.monotone (le_max_right ((-f) y) ((-g) y))))
            rcases le_total ((-f) y) ((-g) y) with h | h
            · exact (min_le_right _ _).trans_eq (by rw [max_eq_right h, g.apply_neg_apply])
            · exact (min_le_left _ _).trans_eq (by rw [max_eq_left h, f.apply_neg_apply])
          map_rel_iff' {x y} := (inf_strictMono f g).le_iff_le }
      map_add_one' x := by
        change min (f (x + 1)) (g (x + 1)) = min (f x) (g x) + 1
        rw [f.map_add_one, g.map_add_one, min_add_add_right] }
  inf_le_left f g x := min_le_left (f x) (g x)
  inf_le_right f g x := min_le_right (f x) (g x)
  le_inf _ _ _ h₁ h₂ x := le_min (h₁ x) (h₂ x)

/-- Pointwise order characterization `f ≤ g ↔ ∀ x, f x ≤ g x` on `PeriodicOrderAutR`. -/
@[simp, grind =] lemma le_def {f g : PeriodicOrderAutR} : f ≤ g ↔ ∀ x : ℝ, f x ≤ g x := Iff.rfl

/-- Evaluation of the pointwise join `(f ⊔ g) x = max (f x) (g x)`. -/
@[simp, grind =] lemma sup_apply (f g : PeriodicOrderAutR) (x : ℝ) :
    (f ⊔ g) x = max (f x) (g x) := rfl

/-- Evaluation of the pointwise meet `(f ⊓ g) x = min (f x) (g x)`. -/
@[simp, grind =] lemma inf_apply (f g : PeriodicOrderAutR) (x : ℝ) :
    (f ⊓ g) x = min (f x) (g x) := rfl

/-- Left translation invariance (`f + g₁ ≤ f + g₂` when `g₁ ≤ g₂`). -/
instance : AddLeftMono PeriodicOrderAutR where
  elim f _ _ h x := f.monotone (h x)

/-- Right translation invariance (`g₁ + f ≤ g₂ + f` when `g₁ ≤ g₂`). -/
instance : AddRightMono PeriodicOrderAutR where
  elim f _ _ h x := h (f x)

/-- Translation `x ↦ x + c` by any real constant `c : ℝ` as an element of `PeriodicOrderAutR`. -/
noncomputable def shift (c : ℝ) : PeriodicOrderAutR where
  toOrderIso := OrderIso.addRight c
  map_add_one' x := by change (x + 1) + c = (x + c) + 1; ring

/-- Evaluation of `shift c` at `x : ℝ`. -/
@[simp, grind =]
lemma shift_apply (c x : ℝ) : shift c x = x + c := rfl

/-- Zero translation `shift 0` equals the identity `0 : PeriodicOrderAutR`. -/
lemma shift_zero : shift 0 = 0 := ext fun x ↦ add_zero x

/-- Composition of translations: `shift (c + d) = shift d + shift c`. -/
lemma shift_add (c d : ℝ) : shift (c + d) = shift d + shift c :=
  ext fun x ↦ by simp [add_assoc]

/-- Inverse of a translation: `-shift c = shift (-c)`. -/
lemma neg_shift (c : ℝ) : -shift c = shift (-c) :=
  ext fun x ↦ by
    apply (shift c).toOrderIso.injective
    have h1 : shift c ((-shift c) x) = x := (shift c).apply_neg_apply x
    have h2 : shift c (shift (-c) x) = x := by simp
    exact h1.trans h2.symm

/-- Natural-number multiple of a translation: `n • shift c = shift ((n : ℝ) * c)`. -/
@[simp]
lemma nsmul_shift (n : ℕ) (c : ℝ) : n • shift c = shift ((n : ℝ) * c) := by
  induction n with
  | zero => simp [shift_zero]
  | succ n ih =>
    rw [succ_nsmul, ih, ← shift_add]
    congr 1
    push_cast
    ring

/-- Central strong order unit `u = shift 1` (`x ↦ x + 1`) of `PeriodicOrderAutR`. -/
noncomputable def unit : PeriodicOrderAutR := shift 1

/-- Evaluation of the strong order unit `unit x = x + 1`. -/
@[simp, grind =]
lemma unit_apply (x : ℝ) : unit x = x + 1 := rfl

/-- Definitional equality `unit = shift 1`. -/
lemma unit_def : unit = shift 1 := rfl

/-- Nonnegativity fact `0 ≤ unit` in `PeriodicOrderAutR`. -/
instance instFactZeroLeUnit : Fact ((0 : PeriodicOrderAutR) ≤ unit) :=
  ⟨fun x ↦ by simp⟩

/-- `unit` is a strong order unit of `PeriodicOrderAutR`. -/
theorem isStrongOrderUnit_unit : Order.IsStrongOrderUnit PeriodicOrderAutR.unit := by
  rw [Order.isStrongOrderUnit_iff_nonneg]
  refine ⟨Fact.out, fun f _ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (f 1)
  refine ⟨N, fun x ↦ ?_⟩
  have hfl : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have h1 : x - (⌊x⌋ : ℝ) ≤ 1 := by linarith
  have hfx : f x = f (x - (⌊x⌋ : ℝ)) + (⌊x⌋ : ℝ) := by
    have heq : x = (x - (⌊x⌋ : ℝ)) + (⌊x⌋ : ℝ) := by ring
    conv_lhs => rw [heq]
    exact f.map_add_intCast _ ⌊x⌋
  have hmono : f (x - (⌊x⌋ : ℝ)) ≤ f 1 := f.monotone h1
  rw [unit_def, nsmul_shift, mul_one, shift_apply, hfx]
  linarith [Int.floor_le x]

section OnePeriodicBump

/-- Base piecewise-linear map `s ↦ min (2 * s) ((s + 1) / 2)` on `[0, 1)`. -/
noncomputable def bumpBase (s : ℝ) : ℝ :=
  min (2 * s) ((s + 1) / 2)

/-- Inverse piecewise-linear map `t ↦ max (t / 2) (2 * t - 1)` on `[0, 1)`. -/
noncomputable def bumpBaseInv (t : ℝ) : ℝ :=
  max (t / 2) (2 * t - 1)

/-- Left inverse identity `bumpBaseInv (bumpBase s) = s` on `ℝ`. -/
lemma bumpBaseInv_bumpBase (s : ℝ) : bumpBaseInv (bumpBase s) = s := by
  simp only [bumpBase, bumpBaseInv]
  rcases le_total s (1 / 3) with hs | hs
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith

/-- Right inverse identity `bumpBase (bumpBaseInv t) = t` on `ℝ`. -/
lemma bumpBase_bumpBaseInv (t : ℝ) : bumpBase (bumpBaseInv t) = t := by
  simp only [bumpBase, bumpBaseInv]
  rcases le_total t (2 / 3) with ht | ht
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; linarith
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; linarith

/-- `bumpBase` preserves nonnegativity. -/
lemma bumpBase_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ bumpBase s :=
  le_min (by linarith) (by linarith)

/-- `bumpBase` maps `(-∞, 1)` into `(-∞, 1)`. -/
lemma bumpBase_lt_one {s : ℝ} (hs : s < 1) : bumpBase s < 1 :=
  (min_le_right _ _).trans_lt (by linarith)

/-- `bumpBaseInv` preserves nonnegativity. -/
lemma bumpBaseInv_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bumpBaseInv t :=
  (div_nonneg ht (by norm_num)).trans (le_max_left _ _)

/-- `bumpBaseInv` maps `(-∞, 1)` into `(-∞, 1)`. -/
lemma bumpBaseInv_lt_one {t : ℝ} (ht : t < 1) : bumpBaseInv t < 1 :=
  max_lt (by linarith) (by linarith)

/-- `bumpBase` is monotone on `ℝ`. -/
lemma bumpBase_mono : Monotone bumpBase :=
  fun _ _ hab ↦ min_le_min (by linarith) (by linarith)

/-- `bumpBaseInv` is monotone on `ℝ`. -/
lemma bumpBaseInv_mono : Monotone bumpBaseInv :=
  fun _ _ hab ↦ max_le_max (by linarith) (by linarith)

/-- `1`-periodic lift of `bumpBase` to `ℝ`. -/
noncomputable def bumpFun (x : ℝ) : ℝ :=
  (⌊x⌋ : ℝ) + bumpBase (Int.fract x)

/-- `1`-periodic lift of `bumpBaseInv` to `ℝ`. -/
noncomputable def bumpInvFun (y : ℝ) : ℝ :=
  (⌊y⌋ : ℝ) + bumpBaseInv (Int.fract y)

/-- The floor of `(k : ℝ) + u` equals `k` whenever `0 ≤ u < 1`. -/
lemma floor_add_of_unit {k : ℤ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ⌊(k : ℝ) + u⌋ = k :=
  Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Left inverse identity `bumpInvFun (bumpFun x) = x` on `ℝ`. -/
lemma bumpInvFun_bumpFun (x : ℝ) : bumpInvFun (bumpFun x) = x := by
  have hf : ⌊bumpFun x⌋ = ⌊x⌋ :=
    floor_add_of_unit (bumpBase_nonneg (Int.fract_nonneg x)) (bumpBase_lt_one (Int.fract_lt_one x))
  dsimp [bumpInvFun]
  have hfr : Int.fract (bumpFun x) = bumpBase (Int.fract x) := by
    rw [Int.fract, hf]; dsimp [bumpFun]; ring
  rw [hf, hfr, bumpBaseInv_bumpBase]
  exact Int.floor_add_fract x

/-- Right inverse identity `bumpFun (bumpInvFun y) = y` on `ℝ`. -/
lemma bumpFun_bumpInvFun (y : ℝ) : bumpFun (bumpInvFun y) = y := by
  have hf : ⌊bumpInvFun y⌋ = ⌊y⌋ :=
    floor_add_of_unit (bumpBaseInv_nonneg (Int.fract_nonneg y))
      (bumpBaseInv_lt_one (Int.fract_lt_one y))
  dsimp [bumpFun]
  have hfr : Int.fract (bumpInvFun y) = bumpBaseInv (Int.fract y) := by
    rw [Int.fract, hf]; dsimp [bumpInvFun]; ring
  rw [hf, hfr, bumpBase_bumpBaseInv]
  exact Int.floor_add_fract y

/-- `bumpFun` is monotone on `ℝ`. -/
lemma bumpFun_mono : Monotone bumpFun := by
  intro x y hxy
  rcases lt_or_eq_of_le (Int.floor_mono hxy) with hlt | heq
  · have hle : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hx1 : bumpFun x < (⌊x⌋ : ℝ) + 1 := by
      dsimp [bumpFun]; linarith [bumpBase_lt_one (Int.fract_lt_one x)]
    have hy0 : (⌊y⌋ : ℝ) ≤ bumpFun y := by
      dsimp [bumpFun]; linarith [bumpBase_nonneg (Int.fract_nonneg y)]
    linarith
  · dsimp [bumpFun]
    have hfr : Int.fract x ≤ Int.fract y := by
      rw [Int.fract, Int.fract, heq]; linarith
    rw [heq]
    linarith [bumpBase_mono hfr]

/-- `bumpInvFun` is monotone on `ℝ`. -/
lemma bumpInvFun_mono : Monotone bumpInvFun := by
  intro x y hxy
  rcases lt_or_eq_of_le (Int.floor_mono hxy) with hlt | heq
  · have hle : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hx1 : bumpInvFun x < (⌊x⌋ : ℝ) + 1 := by
      dsimp [bumpInvFun]; linarith [bumpBaseInv_lt_one (Int.fract_lt_one x)]
    have hy0 : (⌊y⌋ : ℝ) ≤ bumpInvFun y := by
      dsimp [bumpInvFun]; linarith [bumpBaseInv_nonneg (Int.fract_nonneg y)]
    linarith
  · dsimp [bumpInvFun]
    have hfr : Int.fract x ≤ Int.fract y := by
      rw [Int.fract, Int.fract, heq]; linarith
    rw [heq]
    linarith [bumpBaseInv_mono hfr]

/-- Piecewise-linear `1`-periodic order-automorphism `b` lifting
`s ↦ min (2 * s) ((s + 1) / 2)` on `[0, 1)`. -/
noncomputable def bump : PeriodicOrderAutR where
  toOrderIso :=
    { toFun := bumpFun
      invFun := bumpInvFun
      left_inv := bumpInvFun_bumpFun
      right_inv := bumpFun_bumpInvFun
      map_rel_iff' {x y} := by
        change bumpFun x ≤ bumpFun y ↔ x ≤ y
        refine ⟨fun h ↦ ?_, fun h ↦ bumpFun_mono h⟩
        have h' := bumpInvFun_mono h
        rwa [bumpInvFun_bumpFun, bumpInvFun_bumpFun] at h' }
  map_add_one' x := by
    change bumpFun (x + 1) = bumpFun x + 1
    dsimp [bumpFun]
    rw [Int.floor_add_one, Int.fract_add_one]
    push_cast
    ring

/-- Evaluation of `bump` agrees with `bumpFun`. -/
@[simp]
lemma bump_apply (x : ℝ) : bump x = bumpFun x := rfl

/-- `bump` is nonnegative (`0 ≤ bump`) in `PeriodicOrderAutR`. -/
lemma bump_nonneg : (0 : PeriodicOrderAutR) ≤ bump := fun x ↦ by
  rw [zero_apply, bump_apply]
  have hs0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hs1 : Int.fract x < 1 := Int.fract_lt_one x
  have hb : Int.fract x ≤ bumpBase (Int.fract x) := le_min (by linarith) (by linarith)
  dsimp [bumpFun]
  linarith [Int.floor_add_fract x]

/-- `bump` is bounded above by the strong order unit `unit` in `PeriodicOrderAutR`. -/
lemma bump_le_unit : bump ≤ unit := fun x ↦ by
  rw [bump_apply, unit_apply]
  have hb : bumpBase (Int.fract x) < 1 := bumpBase_lt_one (Int.fract_lt_one x)
  dsimp [bumpFun]
  linarith [Int.floor_le x]

/-- `bump` fixes `0`. -/
lemma bump_zero_eq : bump 0 = 0 := by
  rw [bump_apply]
  simp [bumpFun, bumpBase]

/-- Evaluation of `bump` at `1 / 2`: `bump (1 / 2) = 3 / 4`. -/
lemma bump_half_eq : bump (1 / 2 : ℝ) = 3 / 4 := by
  rw [bump_apply]
  have hf : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 := by rw [Int.fract, hf]; norm_num
  dsimp [bumpFun, bumpBase]
  rw [hf, hfr]
  norm_num

end OnePeriodicBump

end PeriodicOrderAutR

end PeriodicOrderAutomorphisms

section DvurecenskijHollandTheorem

namespace PseudoMVAlgebra

/-- Dvurečenskij–Holland unit-interval pseudo MV-algebra $\Gamma(G, u)$ of `1`-periodic
order-automorphisms of `ℝ` with central strong order unit `u(x) = x + 1`. -/
abbrev HollandUnitInterval : Type :=
  UnitIntervalPseudoMV PeriodicOrderAutR PeriodicOrderAutR.unit

namespace HollandUnitInterval

/-- `HollandUnitInterval` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial HollandUnitInterval := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h0 := DFunLike.congr_fun (congr_arg UnitIntervalPseudoMV.val h) 0
  simp only [UnitIntervalPseudoMV.val_zero, PeriodicOrderAutR.zero_apply,
    UnitIntervalPseudoMV.val_one, PeriodicOrderAutR.unit_apply] at h0
  linarith

private lemma val_nonneg_apply (g : HollandUnitInterval) (x : ℝ) : x ≤ g.val x :=
  g.val_nonneg x

private lemma shift_nonneg {s : ℝ} (hs0 : 0 ≤ s) :
    (0 : PeriodicOrderAutR) ≤ PeriodicOrderAutR.shift s :=
  fun x ↦ by simp [hs0]

private lemma shift_le_unit {s : ℝ} (hs1 : s ≤ 1) :
    PeriodicOrderAutR.shift s ≤ PeriodicOrderAutR.unit :=
  fun x ↦ by simp [hs1]

/-- Truncated addition on `HollandUnitInterval` is NOT commutative: the `1`-periodic bump `b` and
the half-shift `h(x) = x + 1/2` satisfy `(b + h)(0) = 3/4 ≠ 1/2 = (h + b)(0)`. -/
theorem not_add_comm : ¬ ∀ x y : HollandUnitInterval, x + y = y + x := by
  intro hcomm
  let b : HollandUnitInterval :=
    ⟨PeriodicOrderAutR.bump, PeriodicOrderAutR.bump_nonneg, PeriodicOrderAutR.bump_le_unit⟩
  let h : HollandUnitInterval :=
    ⟨PeriodicOrderAutR.shift (1 / 2), shift_nonneg (by norm_num), shift_le_unit (by norm_num)⟩
  have heq := DFunLike.congr_fun (congr_arg UnitIntervalPseudoMV.val (hcomm b h)) 0
  simp only [UnitIntervalPseudoMV.val_add, PeriodicOrderAutR.inf_apply,
    PeriodicOrderAutR.add_apply, PeriodicOrderAutR.unit_apply, b, h,
    PeriodicOrderAutR.shift_apply] at heq
  rw [zero_add, PeriodicOrderAutR.bump_half_eq, PeriodicOrderAutR.bump_zero_eq] at heq
  norm_num at heq

private noncomputable def shiftElem (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HollandUnitInterval :=
  ⟨PeriodicOrderAutR.shift s, shift_nonneg hs0, shift_le_unit hs1⟩

private noncomputable def conjShiftElem (g : HollandUnitInterval)
    (hg_half : g ≤ shiftElem (1 / 2) (by norm_num) (by norm_num)) (s : ℝ) :
    HollandUnitInterval :=
  ⟨PeriodicOrderAutR.shift (-s) + g.val + PeriodicOrderAutR.shift s,
   fun x ↦ by
     simp only [PeriodicOrderAutR.add_apply, PeriodicOrderAutR.shift_apply,
       PeriodicOrderAutR.zero_apply]
     linarith [val_nonneg_apply g (x + s)],
   fun x ↦ by
     simp only [PeriodicOrderAutR.add_apply, PeriodicOrderAutR.shift_apply,
       PeriodicOrderAutR.unit_apply]
     have hgx : g.val (x + s) ≤ (x + s) + 1 / 2 := hg_half (x + s)
     linarith⟩

private lemma conj_half_shift_mem {I : PseudoMVIdeal HollandUnitInterval} (hI : I.IsNormal)
    {g : HollandUnitInterval} (hgI : g ∈ I)
    (hg_half : g ≤ shiftElem (1 / 2) (by norm_num) (by norm_num))
    {s : ℝ} (hs0 : 0 ≤ s) (hshalf : s ≤ 1 / 2) :
    conjShiftElem g hg_half s ∈ I := by
  let τ : HollandUnitInterval := shiftElem s hs0 (by linarith)
  have hsum_le : g.val + τ.val ≤ PeriodicOrderAutR.unit := fun x ↦ by
    simp only [τ, shiftElem, PeriodicOrderAutR.add_apply, PeriodicOrderAutR.shift_apply,
      PeriodicOrderAutR.unit_apply]
    have hgx : g.val (x + s) ≤ (x + s) + 1 / 2 := hg_half (x + s)
    linarith
  have hdef : IsPartialAddDefined g τ :=
    (UnitIntervalPseudoMV.isPartialAddDefined_iff_add_le g τ).mpr hsum_le
  have hsubL_eq : pSubL (g + τ) τ = g := by
    rw [pSubL_def]
    exact pMul_add_pNegL_of_isPartialAddDefined hdef
  have hsubR_mem : pSubR (g + τ) τ ∈ I := hI.pSubR_mem_of_pSubL_mem (hsubL_eq.symm ▸ hgI)
  suffices hEq : pSubR (g + τ) τ = conjShiftElem g hg_half s by
    rwa [← hEq]
  apply UnitIntervalPseudoMV.ext
  ext x
  rw [UnitIntervalPseudoMV.val_pSubR, UnitIntervalPseudoMV.val_add_of_isPartialAddDefined hdef]
  simp only [τ, shiftElem, conjShiftElem, PeriodicOrderAutR.sup_apply, PeriodicOrderAutR.add_apply,
    PeriodicOrderAutR.neg_shift, PeriodicOrderAutR.shift_apply, PeriodicOrderAutR.zero_apply]
  exact max_eq_left (by linarith [val_nonneg_apply g (x + s)])

private lemma conj_unit_shift_mem {I : PseudoMVIdeal HollandUnitInterval} (hI : I.IsNormal)
    {g : HollandUnitInterval} (hgI : g ∈ I)
    (hg_half : g ≤ shiftElem (1 / 2) (by norm_num) (by norm_num))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    conjShiftElem g hg_half s ∈ I := by
  have hs20 : 0 ≤ s / 2 := by linarith
  have hs2h : s / 2 ≤ 1 / 2 := by linarith
  let g₁ := conjShiftElem g hg_half (s / 2)
  have hg₁_mem : g₁ ∈ I := conj_half_shift_mem hI hgI hg_half hs20 hs2h
  have hg₁_half : g₁ ≤ shiftElem (1 / 2) (by norm_num) (by norm_num) := fun x ↦ by
    simp only [g₁, conjShiftElem, shiftElem, PeriodicOrderAutR.add_apply,
      PeriodicOrderAutR.shift_apply]
    have hgx : g.val (x + s / 2) ≤ (x + s / 2) + 1 / 2 := hg_half (x + s / 2)
    linarith
  have hg₂_mem := conj_half_shift_mem hI hg₁_mem hg₁_half hs20 hs2h
  convert hg₂_mem using 1
  apply UnitIntervalPseudoMV.ext
  ext x
  simp only [g₁, conjShiftElem, PeriodicOrderAutR.add_apply, PeriodicOrderAutR.shift_apply]
  have harg : x + s / 2 + s / 2 = x + s := by ring
  rw [harg]
  ring

private lemma le_list_sum_of_mem {a : HollandUnitInterval} {xs : List HollandUnitInterval}
    (ha : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_add_right a xs.sum
    · exact (ih hmem).trans (le_add_left b xs.sum)

/-- Every normal ideal of `HollandUnitInterval` is either `⊥` or `⊤`
($\mathcal{N}(\mathrm{HollandUnitInterval}) = \{\bot, \top\}$). -/
theorem eq_bot_or_eq_top_of_isNormal {I : PseudoMVIdeal HollandUnitInterval} (hI : I.IsNormal) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    rw [PseudoMVIdeal.eq_top_iff_one_mem]
    have hex : ∃ f ∈ I, f ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hbot (le_antisymm (fun x hx ↦ PseudoMVIdeal.mem_bot.mpr (hall x hx)) bot_le)
    obtain ⟨f, hfI, hf0⟩ := hex
    have hex_pt : ∃ x₀ : ℝ, x₀ < f.val x₀ := by
      by_contra hall
      push Not at hall
      exact hf0 (UnitIntervalPseudoMV.ext (PeriodicOrderAutR.ext fun x ↦
        le_antisymm (hall x) (val_nonneg_apply f x)))
    obtain ⟨x₀, hx₀⟩ := hex_pt
    let hhalf : HollandUnitInterval := shiftElem (1 / 2) (by norm_num) (by norm_num)
    let g : HollandUnitInterval := f ⊓ hhalf
    have hgI : g ∈ I := I.inf_mem_left hfI hhalf
    have hg_half : g ≤ hhalf := inf_le_right
    have hgx₀ : x₀ < g.val x₀ := lt_min hx₀ (by simp [hhalf, shiftElem])
    set δ := min ((g.val x₀ - x₀) / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hg_band : ∀ (m : ℤ) (z : ℝ), x₀ + (m : ℝ) ≤ z → z ≤ x₀ + (m : ℝ) + δ →
        z + δ ≤ g.val z := by
      intro m z hz₁ hz₂
      have hmono : g.val (x₀ + (m : ℝ)) ≤ g.val z := g.val.monotone hz₁
      have hper : g.val (x₀ + (m : ℝ)) = g.val x₀ + (m : ℝ) := g.val.map_add_intCast x₀ m
      have h2δ : 2 * δ ≤ g.val x₀ - x₀ := by
        have hm : δ ≤ (g.val x₀ - x₀) / 2 := min_le_left _ _
        linarith
      linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    have h1_lt_Kδ : 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
    let cTerm : ℕ → HollandUnitInterval := fun j ↦
      conjShiftElem g hg_half (Int.fract ((j : ℝ) * δ))
    have hcTerm_mem : ∀ j : ℕ, cTerm j ∈ I := fun j ↦
      conj_unit_shift_mem hI hgI hg_half (Int.fract_nonneg _) (Int.fract_lt_one _).le
    have hsum_mem : ∀ m : ℕ, ((List.range m).map cTerm).sum ∈ I := by
      intro m
      induction m with
      | zero => simp [zero_mem I]
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        exact add_mem ih (hcTerm_mem m)
    have hshift_le_sum : shiftElem δ hδ_pos.le hδ_le1 ≤ ((List.range K).map cTerm).sum := by
      intro x
      set t := Int.fract (x₀ + δ - x)
      have ht0 : 0 ≤ t := Int.fract_nonneg (x₀ + δ - x)
      have ht1 : t < 1 := Int.fract_lt_one (x₀ + δ - x)
      let j : ℕ := ⌊t / δ⌋.toNat
      have hj_floor_nonneg : 0 ≤ ⌊t / δ⌋ := Int.floor_nonneg.mpr (div_nonneg ht0 hδ_pos.le)
      have hj_cast : (j : ℝ) = (⌊t / δ⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hj_floor_nonneg
      have hjδ_le : (j : ℝ) * δ ≤ t := by
        rw [hj_cast]
        exact (le_div_iff₀ hδ_pos).mp (Int.floor_le (t / δ))
      have ht_lt_j1δ : t < ((j : ℝ) + 1) * δ := by
        rw [hj_cast]
        exact (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (t / δ))
      have hj_lt_K : j < K := by
        have hlt_real : (j : ℝ) < (K : ℝ) := by
          have h1 : (j : ℝ) * δ < (K : ℝ) * δ := hjδ_le.trans_lt (ht1.trans h1_lt_Kδ)
          exact lt_of_mul_lt_mul_right h1 hδ_pos.le
        exact_mod_cast hlt_real
      have hjδ_lt_one : (j : ℝ) * δ < 1 := hjδ_le.trans_lt ht1
      have hfract_jδ : Int.fract ((j : ℝ) * δ) = (j : ℝ) * δ :=
        Int.fract_eq_self.mpr ⟨mul_nonneg (Nat.cast_nonneg j) hδ_pos.le, hjδ_lt_one⟩
      let m : ℤ := -⌊x₀ + δ - x⌋
      have hxt : x₀ + (m : ℝ) + δ = x + t := by
        dsimp only [m, t]
        rw [Int.fract]
        push_cast
        ring
      have hz_lo : x₀ + (m : ℝ) ≤ x + (j : ℝ) * δ := by linarith
      have hz_hi : x + (j : ℝ) * δ ≤ x₀ + (m : ℝ) + δ := by linarith
      have hc_val : (cTerm j).val x ≥ x + δ := by
        dsimp only [cTerm, conjShiftElem]
        rw [hfract_jδ]
        simp only [PeriodicOrderAutR.add_apply, PeriodicOrderAutR.shift_apply]
        linarith [hg_band m (x + (j : ℝ) * δ) hz_lo hz_hi]
      have hle_sum : cTerm j ≤ ((List.range K).map cTerm).sum :=
        le_list_sum_of_mem (List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt_K, rfl⟩)
      exact hc_val.trans (hle_sum x)
    have hshift_mem : shiftElem δ hδ_pos.le hδ_le1 ∈ I :=
      I.mem_of_le hshift_le_sum (hsum_mem K)
    have h1_le : (1 : HollandUnitInterval) ≤ K • shiftElem δ hδ_pos.le hδ_le1 := by
      intro x
      rw [UnitIntervalPseudoMV.val_nsmul, PeriodicOrderAutR.inf_apply,
        UnitIntervalPseudoMV.val_one, PeriodicOrderAutR.unit_apply]
      change x + 1 ≤ min ((K • PeriodicOrderAutR.shift δ) x) (x + 1)
      rw [PeriodicOrderAutR.nsmul_shift, PeriodicOrderAutR.shift_apply]
      exact le_min (by linarith) le_rfl
    exact I.mem_of_le h1_le (nsmul_mem hshift_mem K)

/-- **Dvurečenskij–Holland Disjointness Theorem**: on `HollandUnitInterval`, no ideal is both
maximal and normal ($\mathcal{M}(\mathrm{HollandUnitInterval}) \cap
\mathcal{N}(\mathrm{HollandUnitInterval}) = \emptyset$). -/
theorem maximalIdeals_inter_normalIdeals_eq_empty :
    maximalIdeals HollandUnitInterval ∩ normalIdeals HollandUnitInterval = ∅ := by
  ext I
  simp only [Set.mem_inter_iff, mem_maximalIdeals, mem_normalIdeals, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨hmax, hnorm⟩
  have hbot : I = ⊥ := (eq_bot_or_eq_top_of_isNormal hnorm).resolve_right hmax.ne_top
  have hbot_max : (⊥ : PseudoMVIdeal HollandUnitInterval).IsMaximal := hbot ▸ hmax
  have hsimple : IsSimplePseudoMV HollandUnitInterval :=
    (isSimplePseudoMV_iff_isMaximal_bot HollandUnitInterval).mpr hbot_max
  exact not_add_comm hsimple.add_comm

end HollandUnitInterval

/-- Existence of a nontrivial Georgescu–Iorgulescu pseudo MV-algebra `M` (`Type`) with
$\mathcal{M}(M) \cap \mathcal{N}(M) = \emptyset$. -/
theorem exists_nontrivial_maximalIdeals_inter_normalIdeals_eq_empty :
    ∃ (M : Type) (_ : PseudoMVAlgebra M),
      Nontrivial M ∧ maximalIdeals M ∩ normalIdeals M = ∅ :=
  ⟨HollandUnitInterval, inferInstance, inferInstance,
    HollandUnitInterval.maximalIdeals_inter_normalIdeals_eq_empty⟩

end PseudoMVAlgebra

end DvurecenskijHollandTheorem
