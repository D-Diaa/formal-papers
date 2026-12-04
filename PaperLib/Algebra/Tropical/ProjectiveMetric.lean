module

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Data.Matrix.BirkhoffContraction

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Lattice

/-!
# Tropical Projective Space and the Tropical Hilbert Projective Metric

This module develops tropical projective space $\mathbb{TP}(\iota, G)$, the tropical projective
simplex $\Delta(\iota, G)$, and the tropical Hilbert projective metric $d_{\mathbb{H}}$ (both on
finite tuples $\iota \to G$ and in extended form on $\iota \to \mathrm{MaxTropical}\;
(\mathrm{WithBot}\; G)$), together with projective invariance, the bridge to
`TauCeti.hilbertProjectiveDist`, and $1$-Lipschitz non-expansiveness of max-plus linear maps.

## Main declarations

* `MaxTropical.tropProjectiveSetoid`, `MaxTropical.TropProjective`, `MaxTropical.tropSimplex`,
  `MaxTropical.normalizeTropVec`, `MaxTropical.tropProjectiveEquivSimplex`: tropical projective
  space and its canonical bijection with the tropical simplex.
* `MaxTropical.tropHilbertDist`, `MaxTropical.tropHilbertDist_eq_tauCeti`: finite tropical Hilbert
  projective metric and its identification with `TauCeti.hilbertProjectiveDist ∘ Real.exp`.
* `MaxTropical.tropHilbertEDist`: extended tropical Hilbert projective distance on
  `ι → MaxTropical (WithBot G)`, taking `⊤` when either vector is `0` or supports differ.
* `Matrix.tropHilbertDist_mulVec_le`, `Matrix.tropHilbertEDist_mulVec_le`: $1$-Lipschitz
  non-expansiveness of max-plus matrix multiplication under the tropical Hilbert projective metric.
* `MaxTropical.exists_tropHilbertDist_strict_contraction`,
  `MaxTropical.exists_tropHilbertEDist_top_and_zero_witness`: nontrivial concrete witnesses.
-/

public section

namespace MaxTropical

section PrivateHelpers

private lemma eq_trop_unbotD {G : Type*} [Zero G] {x : MaxTropical (WithBot G)} (hx : x ≠ 0) :
    x = trop ((WithBot.unbotD 0 (untrop x) : G) : WithBot G) := by
  apply untrop_injective
  cases h : untrop x with
  | bot => exact absurd (untrop_injective h) hx
  | coe a => simp

private lemma unbotD_trop_coe {G : Type*} [Zero G] (a : G) :
    WithBot.unbotD 0 (untrop (trop (a : WithBot G))) = a :=
  rfl

private lemma trop_coe_div_trop_coe {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (a b : G) :
    trop (a : WithBot G) / trop (b : WithBot G) = trop ((a - b : G) : WithBot G) :=
  div_trop_coe a b

private lemma trop_coe_mul_trop_coe {G : Type*} [AddCommGroup G] (a b : G) :
    trop (a : WithBot G) * trop (b : WithBot G) = trop ((a + b : G) : WithBot G) := by
  apply untrop_injective
  simp [← WithBot.coe_add]

private lemma trop_coe_le_iff {G : Type*} [Preorder G] (a b : G) :
    trop (a : WithBot G) ≤ trop (b : WithBot G) ↔ a ≤ b := by
  rw [← untrop_le_iff, untrop_trop, untrop_trop, WithBot.coe_le_coe]

private lemma unbotD_mul_trop_coe {G : Type*} [AddCommGroup G]
    (c : G) {x : MaxTropical (WithBot G)} (hx : x ≠ 0) :
    WithBot.unbotD 0 (untrop (trop (c : WithBot G) * x)) =
      c + WithBot.unbotD 0 (untrop x) := by
  conv_lhs => rw [eq_trop_unbotD hx, trop_coe_mul_trop_coe, unbotD_trop_coe]

end PrivateHelpers

/-! ### Tropical Projective Space and Tropical Simplex -/

section ProjectiveSpace

variable (ι G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Tropical projective equivalence on nonzero vectors in `ι → MaxTropical (WithBot G)`:
`y` is a tropical scalar multiple `trop (c : WithBot G) * x i` of `x` for some `c : G`. -/
@[expose] def tropProjectiveSetoid : Setoid {x : ι → MaxTropical (WithBot G) // x ≠ 0} where
  r x y := ∃ c : G, ∀ i, y.1 i = trop (c : WithBot G) * x.1 i
  iseqv :=
    { refl := fun x ↦ ⟨0, fun i ↦ by simp⟩
      symm := by
        rintro x y ⟨c, hc⟩
        refine ⟨-c, fun i ↦ ?_⟩
        rw [hc i, ← mul_assoc, ← trop_add, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero,
          trop_zero, one_mul]
      trans := by
        rintro x y z ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        refine ⟨c₂ + c₁, fun i ↦ ?_⟩
        rw [h₂ i, h₁ i, ← mul_assoc, ← trop_add, ← WithBot.coe_add] }

/-- The **tropical projective space** $\mathbb{TP}(\iota, G)$ formed by quotienting nonzero
tuples in `ι → MaxTropical (WithBot G)` by uniform finite tropical scalar multiplication. -/
abbrev TropProjective : Type _ :=
  Quotient (tropProjectiveSetoid ι G)

/-- The **tropical projective simplex** $\Delta(\iota, G)$ consisting of vectors in
`ι → MaxTropical (WithBot G)` whose coordinates are all at most `1 = trop 0` and attain `1` at
some coordinate. -/
@[expose] def tropSimplex : Set (ι → MaxTropical (WithBot G)) :=
  {w | (∀ i, w i ≤ 1) ∧ ∃ i, w i = 1}

variable {ι G}

omit [LinearOrder G] [IsOrderedAddMonoid G] in
/-- Defining equivalence characterization for `MaxTropical.tropProjectiveSetoid`. -/
theorem tropProjectiveSetoid_iff {x y : {x : ι → MaxTropical (WithBot G) // x ≠ 0}} :
    tropProjectiveSetoid ι G x y ↔ ∃ c : G, ∀ i, y.1 i = trop (c : WithBot G) * x.1 i :=
  Iff.rfl

omit [IsOrderedAddMonoid G] in
/-- Membership characterization for `MaxTropical.tropSimplex`. -/
@[simp, grind =]
theorem mem_tropSimplex_iff {w : ι → MaxTropical (WithBot G)} :
    w ∈ tropSimplex ι G ↔ (∀ i, w i ≤ 1) ∧ ∃ i, w i = 1 :=
  Iff.rfl

omit [IsOrderedAddMonoid G] in
/-- Every element of `MaxTropical.tropSimplex` is nonzero. -/
theorem ne_zero_of_mem_tropSimplex {w : ι → MaxTropical (WithBot G)} (hw : w ∈ tropSimplex ι G) :
    w ≠ 0 := by
  obtain ⟨_, i, hi⟩ := hw
  intro h0
  have h1 : (1 : MaxTropical (WithBot G)) = 0 := by rw [← hi, h0]; rfl
  have h1' : (0 : WithBot G) = ⊥ := congrArg untrop h1
  exact WithBot.coe_ne_bot h1'

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private lemma le_univ_sup [Fintype ι] (x : ι → MaxTropical (WithBot G)) (i : ι) :
    x i ≤ Finset.univ.sup x :=
  Finset.le_sup (f := x) (Finset.mem_univ i)

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private lemma univ_sup_eq_sup' [Fintype ι] (x : ι → MaxTropical (WithBot G))
    (hne : (Finset.univ : Finset ι).Nonempty) :
    Finset.univ.sup x = Finset.univ.sup' hne x :=
  le_antisymm (Finset.sup_le fun _ hi ↦ Finset.le_sup' x hi)
    (Finset.sup'_le hne x fun _ _hi ↦ le_univ_sup x _)

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private lemma exists_eq_univ_sup [Fintype ι] (x : ι → MaxTropical (WithBot G)) (hx : x ≠ 0) :
    ∃ i, x i = Finset.univ.sup x := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hempty
    exact hx (funext fun i ↦ (hempty.false i).elim)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne x
  exact ⟨i, by rw [univ_sup_eq_sup' x hne, hi]⟩

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private lemma univ_sup_ne_zero [Fintype ι] {x : ι → MaxTropical (WithBot G)} (hx : x ≠ 0) :
    Finset.univ.sup x ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  intro h0
  have hle : x i₀ ≤ 0 := h0 ▸ le_univ_sup x i₀
  exact hi₀ (le_antisymm hle (by change untrop (0 : MaxTropical (WithBot G)) ≤ untrop (x i₀); simp))

omit [IsOrderedAddMonoid G] in
private lemma univ_sup_eq_one_of_mem_tropSimplex [Fintype ι] {w : ι → MaxTropical (WithBot G)}
    (hw : w ∈ tropSimplex ι G) : Finset.univ.sup w = 1 := by
  obtain ⟨hle, i, hi⟩ := hw
  refine le_antisymm ?_ (hi ▸ le_univ_sup w i)
  exact Finset.sup_le fun j _ ↦ hle j

private lemma univ_sup_smul [Fintype ι] (c : G) (x : ι → MaxTropical (WithBot G)) :
    Finset.univ.sup (fun i ↦ trop (c : WithBot G) * x i) =
      trop (c : WithBot G) * Finset.univ.sup x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty
    rw [h0, Finset.sup_empty, Finset.sup_empty]
    change (0 : MaxTropical (WithBot G)) = trop (c : WithBot G) * 0
    simp
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne x
  have hle : ∀ j, trop (c : WithBot G) * x j ≤ trop (c : WithBot G) * x i₀ := fun j ↦
    mul_le_mul_right (hi₀ ▸ Finset.le_sup' x (Finset.mem_univ j)) (trop (c : WithBot G))
  have hsup : Finset.univ.sup (fun j ↦ trop (c : WithBot G) * x j) =
      trop (c : WithBot G) * x i₀ :=
    le_antisymm (Finset.sup_le fun j _ ↦ hle j)
      (le_univ_sup (fun j ↦ trop (c : WithBot G) * x j) i₀)
  rw [hsup, univ_sup_eq_sup' x hne, ← hi₀]

/-- Tropical normalization of a nonzero vector `x : ι → MaxTropical (WithBot G)` dividing every
coordinate by its supremum coordinate so the maximum coordinate equals `1 = trop 0`. -/
@[expose] noncomputable def normalizeTropVec [Fintype ι] (x : ι → MaxTropical (WithBot G)) :
    ι → MaxTropical (WithBot G) :=
  fun i ↦ x i / Finset.univ.sup x

/-- Unfolding formula for `MaxTropical.normalizeTropVec`. -/
theorem normalizeTropVec_def [Fintype ι] (x : ι → MaxTropical (WithBot G)) :
    normalizeTropVec x = fun i ↦ x i / Finset.univ.sup x :=
  rfl

/-- Coordinatewise evaluation of `MaxTropical.normalizeTropVec`. -/
@[simp, grind =]
theorem normalizeTropVec_apply [Fintype ι] (x : ι → MaxTropical (WithBot G)) (i : ι) :
    normalizeTropVec x i = x i / Finset.univ.sup x :=
  rfl

/-- If `x ≠ 0`, `normalizeTropVec x` belongs to `MaxTropical.tropSimplex`. -/
theorem normalizeTropVec_mem_tropSimplex [Fintype ι] {x : ι → MaxTropical (WithBot G)}
    (hx : x ≠ 0) : normalizeTropVec x ∈ tropSimplex ι G := by
  have hm : Finset.univ.sup x ≠ 0 := univ_sup_ne_zero hx
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hle : x i ≤ Finset.univ.sup x := le_univ_sup x i
    rw [normalizeTropVec_apply, div_eq_mul_inv]
    calc
      x i * (Finset.univ.sup x)⁻¹ ≤ Finset.univ.sup x * (Finset.univ.sup x)⁻¹ :=
        mul_le_mul_left hle (Finset.univ.sup x)⁻¹
      _ = 1 := Semifield.mul_inv_cancel _ hm
  · obtain ⟨i₀, hi₀⟩ := exists_eq_univ_sup x hx
    refine ⟨i₀, ?_⟩
    rw [normalizeTropVec_apply, hi₀, div_eq_mul_inv, Semifield.mul_inv_cancel _ hm]

/-- `normalizeTropVec x` is fixed if `x` already lies in `MaxTropical.tropSimplex`. -/
theorem normalizeTropVec_of_mem_tropSimplex [Fintype ι] {w : ι → MaxTropical (WithBot G)}
    (hw : w ∈ tropSimplex ι G) : normalizeTropVec w = w := by
  ext i
  rw [normalizeTropVec_apply, univ_sup_eq_one_of_mem_tropSimplex hw, div_one]

/-- Every nonzero vector `x` is tropically projectively equivalent to `normalizeTropVec x`. -/
theorem tropProjectiveSetoid_normalizeTropVec [Fintype ι] {x : ι → MaxTropical (WithBot G)}
    (hx : x ≠ 0) :
    tropProjectiveSetoid ι G ⟨x, hx⟩
      ⟨normalizeTropVec x, ne_zero_of_mem_tropSimplex (normalizeTropVec_mem_tropSimplex hx)⟩ := by
  have hm : Finset.univ.sup x ≠ 0 := univ_sup_ne_zero hx
  set m : G := WithBot.unbotD 0 (untrop (Finset.univ.sup x))
  have hm_eq : Finset.univ.sup x = trop (m : WithBot G) := eq_trop_unbotD hm
  refine ⟨-m, fun i ↦ ?_⟩
  change normalizeTropVec x i = trop ((-m : G) : WithBot G) * x i
  rw [normalizeTropVec_apply, div_eq_mul_inv, hm_eq, inv_trop_coe, mul_comm]

/-- Two nonzero vectors have the same normalized representative if and only if they are
projectively equivalent. -/
theorem normalizeTropVec_eq_iff [Fintype ι] {x y : ι → MaxTropical (WithBot G)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizeTropVec x = normalizeTropVec y ↔ tropProjectiveSetoid ι G ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · intro h
    have hmx := univ_sup_ne_zero hx
    have hmy := univ_sup_ne_zero hy
    set mx : G := WithBot.unbotD 0 (untrop (Finset.univ.sup x))
    set my : G := WithBot.unbotD 0 (untrop (Finset.univ.sup y))
    have hmx_eq : Finset.univ.sup x = trop (mx : WithBot G) := eq_trop_unbotD hmx
    have hmy_eq : Finset.univ.sup y = trop (my : WithBot G) := eq_trop_unbotD hmy
    refine ⟨my - mx, fun i ↦ ?_⟩
    have hi := congrFun h i
    rw [normalizeTropVec_apply, normalizeTropVec_apply, div_eq_mul_inv, div_eq_mul_inv,
      hmx_eq, hmy_eq, inv_trop_coe, inv_trop_coe] at hi
    change y i = trop ((my - mx : G) : WithBot G) * x i
    calc
      y i = (y i * trop ((-my : G) : WithBot G)) * trop (my : WithBot G) := by
        rw [mul_assoc, trop_coe_mul_trop_coe, neg_add_cancel, WithBot.coe_zero, trop_zero, mul_one]
      _ = (x i * trop ((-mx : G) : WithBot G)) * trop (my : WithBot G) := by rw [hi]
      _ = trop ((my - mx : G) : WithBot G) * x i := by
        rw [mul_assoc, trop_coe_mul_trop_coe, mul_comm, sub_eq_add_neg, add_comm]
  · rintro ⟨c, hc⟩
    dsimp only at hc
    ext i
    rw [normalizeTropVec_apply, normalizeTropVec_apply]
    have hy_eq : y = fun j ↦ trop (c : WithBot G) * x j := funext hc
    have hmax : Finset.univ.sup y = trop (c : WithBot G) * Finset.univ.sup x := by
      rw [hy_eq]
      exact univ_sup_smul c x
    rw [hc i, hmax, div_eq_mul_inv, div_eq_mul_inv, mul_comm (trop (c : WithBot G)) (x i),
      mul_inv (trop (c : WithBot G)) (Finset.univ.sup x), ← mul_assoc, mul_assoc (x i),
      Semifield.mul_inv_cancel _ (trop_coe_ne_zero c), mul_one]

/-- Canonical bijection between tropical projective space `MaxTropical.TropProjective ι G` and
the tropical simplex `MaxTropical.tropSimplex ι G`. -/
@[expose] noncomputable def tropProjectiveEquivSimplex [Fintype ι] :
    TropProjective ι G ≃ tropSimplex ι G where
  toFun := Quotient.lift
    (fun x ↦ ⟨normalizeTropVec x.1, normalizeTropVec_mem_tropSimplex x.2⟩)
    (fun _ _ h ↦ Subtype.ext ((normalizeTropVec_eq_iff _ _).mpr h))
  invFun w := Quotient.mk (tropProjectiveSetoid ι G) ⟨w.1, ne_zero_of_mem_tropSimplex w.2⟩
  left_inv q := Quotient.inductionOn q fun x ↦ by
    apply Quotient.sound
    exact (tropProjectiveSetoid ι G).symm (tropProjectiveSetoid_normalizeTropVec x.2)
  right_inv w := Subtype.ext (normalizeTropVec_of_mem_tropSimplex w.2)

/-- Forward evaluation of `MaxTropical.tropProjectiveEquivSimplex`. -/
@[simp, grind =]
theorem tropProjectiveEquivSimplex_apply [Fintype ι]
    (x : {x : ι → MaxTropical (WithBot G) // x ≠ 0}) :
    (tropProjectiveEquivSimplex (Quotient.mk (tropProjectiveSetoid ι G) x) :
      ι → MaxTropical (WithBot G)) = normalizeTropVec x.1 :=
  rfl

/-- Inverse evaluation of `MaxTropical.tropProjectiveEquivSimplex`. -/
@[simp, grind =]
theorem tropProjectiveEquivSimplex_symm_apply [Fintype ι] (w : tropSimplex ι G) :
    tropProjectiveEquivSimplex.symm w =
      Quotient.mk (tropProjectiveSetoid ι G) ⟨w.1, ne_zero_of_mem_tropSimplex w.2⟩ :=
  rfl

end ProjectiveSpace

/-! ### Finite Tropical Hilbert Projective Metric -/

section FiniteHilbertMetric

variable {ι G : Type*} [Fintype ι] [Nonempty ι]

/-- The **finite tropical Hilbert projective distance** between `x, y : ι → G`:
`max_i (x i - y i) - min_i (x i - y i)`. -/
@[expose] def tropHilbertDist [AddCommGroup G] [LinearOrder G] (x y : ι → G) : G :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) -
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i)

/-- Unfolding formula for `MaxTropical.tropHilbertDist`. -/
theorem tropHilbertDist_def [AddCommGroup G] [LinearOrder G] (x y : ι → G) :
    tropHilbertDist x y =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) :=
  rfl

section OrderedGroup

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Every coordinate difference `(x i - y i) - (x j - y j)` is at most `tropHilbertDist x y`. -/
theorem sub_sub_sub_le_tropHilbertDist (x y : ι → G) (i j : ι) :
    (x i - y i) - (x j - y j) ≤ tropHilbertDist x y := by
  have hi : x i - y i ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k - y k) :=
    Finset.le_sup' (fun k ↦ x k - y k) (Finset.mem_univ i)
  have hj : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ x k - y k) ≤ x j - y j :=
    Finset.inf'_le (fun k ↦ x k - y k) (Finset.mem_univ j)
  exact sub_le_sub hi hj

omit [IsOrderedAddMonoid G] in
/-- `tropHilbertDist x y` is bounded above by `C` whenever `(x i - y i) - (x j - y j) ≤ C` for
all `i, j : ι`. -/
theorem tropHilbertDist_le {x y : ι → G} {C : G}
    (h : ∀ i j, (x i - y i) - (x j - y j) ≤ C) : tropHilbertDist x y ≤ C := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ x k - y k)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ x k - y k)
  rw [tropHilbertDist_def, hi, hj]
  exact h i j

/-- `tropHilbertDist x y` is nonnegative. -/
theorem tropHilbertDist_nonneg (x y : ι → G) : 0 ≤ tropHilbertDist x y := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h := sub_sub_sub_le_tropHilbertDist x y i₀ i₀
  rwa [sub_self] at h

/-- Every vector has tropical Hilbert distance `0` from itself. -/
@[simp]
theorem tropHilbertDist_self (x : ι → G) : tropHilbertDist x x = 0 := by
  apply le_antisymm _ (tropHilbertDist_nonneg x x)
  exact tropHilbertDist_le fun i j ↦ by simp

/-- Symmetry of the tropical Hilbert projective metric. -/
theorem tropHilbertDist_comm (x y : ι → G) : tropHilbertDist x y = tropHilbertDist y x := by
  refine le_antisymm ?_ ?_
  · refine tropHilbertDist_le fun i j ↦ ?_
    have h := sub_sub_sub_le_tropHilbertDist y x j i
    convert h using 1
    abel
  · refine tropHilbertDist_le fun i j ↦ ?_
    have h := sub_sub_sub_le_tropHilbertDist x y j i
    convert h using 1
    abel

/-- Triangle inequality for the tropical Hilbert projective metric. -/
theorem tropHilbertDist_triangle (x y z : ι → G) :
    tropHilbertDist x z ≤ tropHilbertDist x y + tropHilbertDist y z := by
  refine tropHilbertDist_le fun i j ↦ ?_
  have h1 := sub_sub_sub_le_tropHilbertDist x y i j
  have h2 := sub_sub_sub_le_tropHilbertDist y z i j
  have hid : (x i - z i) - (x j - z j) =
      ((x i - y i) - (x j - y j)) + ((y i - z i) - (y j - z j)) := by abel
  rw [hid]
  exact add_le_add h1 h2

/-- Projective invariance under adding a constant shift to the left vector. -/
@[simp]
theorem tropHilbertDist_add_const_left (c : G) (x y : ι → G) :
    tropHilbertDist (fun i ↦ x i + c) y = tropHilbertDist x y := by
  refine le_antisymm (tropHilbertDist_le fun i j ↦ ?_) (tropHilbertDist_le fun i j ↦ ?_)
  · have h := sub_sub_sub_le_tropHilbertDist x y i j
    convert h using 1
    abel
  · have h := sub_sub_sub_le_tropHilbertDist (fun k ↦ x k + c) y i j
    convert h using 1
    abel

/-- Projective invariance under adding a constant shift to the right vector. -/
@[simp]
theorem tropHilbertDist_add_const_right (c : G) (x y : ι → G) :
    tropHilbertDist x (fun i ↦ y i + c) = tropHilbertDist x y := by
  rw [tropHilbertDist_comm, tropHilbertDist_add_const_left, tropHilbertDist_comm]

/-- `tropHilbertDist x y = 0` holds if and only if `x` and `y` differ by a constant shift. -/
theorem tropHilbertDist_eq_zero_iff {x y : ι → G} :
    tropHilbertDist x y = 0 ↔ ∃ c : G, ∀ i, x i = y i + c := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨x i₀ - y i₀, fun i ↦ ?_⟩
    have h1 := (sub_sub_sub_le_tropHilbertDist x y i i₀).trans h.le
    have h2 := (sub_sub_sub_le_tropHilbertDist x y i₀ i).trans h.le
    have heq : x i - y i = x i₀ - y i₀ := le_antisymm (sub_nonpos.mp h1) (sub_nonpos.mp h2)
    exact eq_add_of_sub_eq' heq
  · rintro ⟨c, hc⟩
    have hx : x = fun i ↦ y i + c := funext hc
    rw [hx, tropHilbertDist_add_const_left, tropHilbertDist_self]

end OrderedGroup

/-- Identification of `MaxTropical.tropHilbertDist` on `ι → ℝ` with
`TauCeti.hilbertProjectiveDist (Real.exp ∘ x) (Real.exp ∘ y)`. -/
theorem tropHilbertDist_eq_tauCeti (x y : ι → ℝ) :
    tropHilbertDist x y = TauCeti.hilbertProjectiveDist (Real.exp ∘ x) (Real.exp ∘ y) := by
  have hlog : ∀ i j : ι,
      Real.log (Real.exp (x i) * Real.exp (y j) / (Real.exp (y i) * Real.exp (x j))) =
        (x i - y i) - (x j - y j) := fun i j ↦ by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.log_exp]
    ring
  refine le_antisymm ?_ ?_
  · refine tropHilbertDist_le fun i j ↦ ?_
    rw [← hlog i j]
    exact TauCeti.log_le_hilbertProjectiveDist (Real.exp ∘ x) (Real.exp ∘ y) i j
  · refine TauCeti.hilbertProjectiveDist_le (fun i j ↦ ?_) (tropHilbertDist_nonneg x y)
    change Real.log (Real.exp (x i) * Real.exp (y j) / (Real.exp (y i) * Real.exp (x j))) ≤ _
    rw [hlog i j]
    exact sub_sub_sub_le_tropHilbertDist x y i j

end FiniteHilbertMetric

/-! ### Extended Tropical Hilbert Metric on `ι → MaxTropical (WithBot G)` -/

section ExtendedHilbertMetric

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
/-- Finite active support `{i : ι | x i ≠ 0}` of `x : ι → MaxTropical (WithBot G)`. -/
noncomputable def tropActiveSupport (x : ι → MaxTropical (WithBot G)) : Finset ι :=
  @Finset.filter ι (fun i ↦ x i ≠ 0) (fun i ↦ Classical.propDecidable (x i ≠ 0)) Finset.univ

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
/-- Unfolding formula for `MaxTropical.tropActiveSupport`. -/
theorem tropActiveSupport_def (x : ι → MaxTropical (WithBot G)) :
    tropActiveSupport x =
      @Finset.filter ι (fun i ↦ x i ≠ 0) (fun i ↦ Classical.propDecidable (x i ≠ 0))
        Finset.univ := by
  rfl

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
/-- Membership characterization for `MaxTropical.tropActiveSupport`. -/
@[simp, grind =]
theorem mem_tropActiveSupport {x : ι → MaxTropical (WithBot G)} {i : ι} :
    i ∈ tropActiveSupport x ↔ x i ≠ 0 := by
  simp [tropActiveSupport_def]

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
/-- Every nonzero vector `x : ι → MaxTropical (WithBot G)` has nonempty `tropActiveSupport`. -/
theorem tropActiveSupport_nonempty {x : ι → MaxTropical (WithBot G)} (hx : x ≠ 0) :
    (tropActiveSupport x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hx
  ext i
  have hi : i ∉ tropActiveSupport x := h ▸ Finset.notMem_empty i
  simpa [mem_tropActiveSupport] using hi

/-- The **extended tropical Hilbert projective distance** on `ι → MaxTropical (WithBot G)`,
taking values in `WithTop G`. On nonzero vectors sharing the same nonempty finite support `S`, it
equals `max_{i ∈ S} (x i - y i) - min_{i ∈ S} (x i - y i)`; if either vector is `0` or their
supports differ, it equals `⊤`. -/
noncomputable def tropHilbertEDist (x y : ι → MaxTropical (WithBot G)) : WithTop G :=
  @dite (WithTop G) (x ≠ 0 ∧ y ≠ 0 ∧ ∀ i, (x i = 0 ↔ y i = 0))
    (Classical.propDecidable _)
    (fun h ↦
      let S := tropActiveSupport x
      have hS : S.Nonempty := tropActiveSupport_nonempty h.1
      let d : ι → G := fun i ↦ WithBot.unbotD 0 (untrop (x i / y i))
      ((S.sup' hS d - S.inf' hS d : G) : WithTop G))
    (fun _ ↦ ⊤)

/-- Unfolding formula for `MaxTropical.tropHilbertEDist`. -/
theorem tropHilbertEDist_def (x y : ι → MaxTropical (WithBot G)) :
    tropHilbertEDist x y =
      @dite (WithTop G) (x ≠ 0 ∧ y ≠ 0 ∧ ∀ i, (x i = 0 ↔ y i = 0))
        (Classical.propDecidable _)
        (fun h ↦
          let S := tropActiveSupport x
          have hS : S.Nonempty := tropActiveSupport_nonempty h.1
          let d : ι → G := fun i ↦ WithBot.unbotD 0 (untrop (x i / y i))
          ((S.sup' hS d - S.inf' hS d : G) : WithTop G))
        (fun _ ↦ ⊤) := by
  rfl

private lemma trop_sub_eq_unbotD_div {x y : MaxTropical (WithBot G)} (hx : x ≠ 0) (hy : y ≠ 0) :
    WithBot.unbotD 0 (untrop (x / y)) =
      WithBot.unbotD 0 (untrop x) - WithBot.unbotD 0 (untrop y) := by
  conv_lhs => rw [eq_trop_unbotD hx, eq_trop_unbotD hy, trop_coe_div_trop_coe, unbotD_trop_coe]

/-- Finite-support evaluation of `MaxTropical.tropHilbertEDist` on nonzero vectors sharing the same
active support. -/
theorem tropHilbertEDist_eq_coe_of_support {x y : ι → MaxTropical (WithBot G)}
    (hx : x ≠ 0) (hy : y ≠ 0) (hsupp : ∀ i, (x i = 0 ↔ y i = 0)) :
    tropHilbertEDist x y =
      (((tropActiveSupport x).sup' (tropActiveSupport_nonempty hx)
          (fun i ↦ WithBot.unbotD 0 (untrop (x i / y i))) -
        (tropActiveSupport x).inf' (tropActiveSupport_nonempty hx)
          (fun i ↦ WithBot.unbotD 0 (untrop (x i / y i))) : G) : WithTop G) := by
  simp [tropHilbertEDist_def, hx, hy, hsupp]

/-- Infinite-distance (`⊤`) characterization of `MaxTropical.tropHilbertEDist` when either vector
vanishes or active supports differ. -/
theorem tropHilbertEDist_eq_top_of_not {x y : ι → MaxTropical (WithBot G)}
    (h : ¬ (x ≠ 0 ∧ y ≠ 0 ∧ ∀ i, (x i = 0 ↔ y i = 0))) : tropHilbertEDist x y = ⊤ := by
  simp [tropHilbertEDist_def, h]

/-- If the left vector is `0`, `tropHilbertEDist x y = ⊤`. -/
theorem tropHilbertEDist_eq_top_of_zero_left {y : ι → MaxTropical (WithBot G)} :
    tropHilbertEDist 0 y = ⊤ :=
  tropHilbertEDist_eq_top_of_not fun h ↦ h.1 rfl

/-- If the right vector is `0`, `tropHilbertEDist x y = ⊤`. -/
theorem tropHilbertEDist_eq_top_of_zero_right {x : ι → MaxTropical (WithBot G)} :
    tropHilbertEDist x 0 = ⊤ :=
  tropHilbertEDist_eq_top_of_not fun h ↦ h.2.1 rfl

/-- If `x` and `y` have differing finite supports, `tropHilbertEDist x y = ⊤`. -/
theorem tropHilbertEDist_eq_top_of_exists_ne_support {x y : ι → MaxTropical (WithBot G)}
    (h : ∃ i, (x i = 0) ≠ (y i = 0)) : tropHilbertEDist x y = ⊤ :=
  tropHilbertEDist_eq_top_of_not fun h0 ↦ by
    obtain ⟨i, hi⟩ := h
    exact hi (propext (h0.2.2 i))

/-- Upper bound for `tropHilbertEDist x y` when `x, y ≠ 0` have the same support and all
active coordinate differences satisfy `(x i - y i) - (x j - y j) ≤ C`. -/
theorem tropHilbertEDist_le_coe {x y : ι → MaxTropical (WithBot G)} {C : G}
    (hx : x ≠ 0) (hy : y ≠ 0) (hsupp : ∀ i, (x i = 0 ↔ y i = 0))
    (h : ∀ i j, x i ≠ 0 → x j ≠ 0 →
      WithBot.unbotD 0 (untrop (x i / y i)) - WithBot.unbotD 0 (untrop (x j / y j)) ≤ C) :
    tropHilbertEDist x y ≤ (C : WithTop G) := by
  rw [tropHilbertEDist_eq_coe_of_support hx hy hsupp, WithTop.coe_le_coe]
  set S := tropActiveSupport x
  have hS : S.Nonempty := tropActiveSupport_nonempty hx
  let d : ι → G := fun k ↦ WithBot.unbotD 0 (untrop (x k / y k))
  obtain ⟨i, hiS, hi⟩ := Finset.exists_mem_eq_sup' hS d
  obtain ⟨j, hjS, hj⟩ := Finset.exists_mem_eq_inf' hS d
  rw [hi, hj]
  exact h i j (mem_tropActiveSupport.mp hiS) (mem_tropActiveSupport.mp hjS)

/-- Nonnegativity of `tropHilbertEDist x y`. -/
theorem tropHilbertEDist_nonneg (x y : ι → MaxTropical (WithBot G)) :
    (0 : WithTop G) ≤ tropHilbertEDist x y := by
  classical
  by_cases h : x ≠ 0 ∧ y ≠ 0 ∧ ∀ i, (x i = 0 ↔ y i = 0)
  · rw [tropHilbertEDist_eq_coe_of_support h.1 h.2.1 h.2.2]
    change ((0 : G) : WithTop G) ≤ _
    rw [WithTop.coe_le_coe]
    obtain ⟨i, hiS⟩ := tropActiveSupport_nonempty h.1
    set d : ι → G := fun k ↦ WithBot.unbotD 0 (untrop (x k / y k))
    have hle : d i ≤ (tropActiveSupport x).sup' (tropActiveSupport_nonempty h.1) d :=
      Finset.le_sup' d hiS
    have hge : (tropActiveSupport x).inf' (tropActiveSupport_nonempty h.1) d ≤ d i :=
      Finset.inf'_le d hiS
    exact sub_nonneg.mpr (hge.trans hle)
  · rw [tropHilbertEDist_eq_top_of_not h]
    exact le_top

/-- Every nonzero vector is at extended tropical Hilbert distance `0` from itself. -/
@[simp]
theorem tropHilbertEDist_self {x : ι → MaxTropical (WithBot G)} (hx : x ≠ 0) :
    tropHilbertEDist x x = 0 := by
  refine le_antisymm ?_ (tropHilbertEDist_nonneg x x)
  change tropHilbertEDist x x ≤ ((0 : G) : WithTop G)
  refine tropHilbertEDist_le_coe hx hx (fun _ ↦ Iff.rfl) fun i j hi hj ↦ ?_
  rw [div_eq_mul_inv, Semifield.mul_inv_cancel _ hi, div_eq_mul_inv, Semifield.mul_inv_cancel _ hj,
    sub_self]

/-- Symmetry of `tropHilbertEDist`. -/
theorem tropHilbertEDist_comm (x y : ι → MaxTropical (WithBot G)) :
    tropHilbertEDist x y = tropHilbertEDist y x := by
  classical
  by_cases h : x ≠ 0 ∧ y ≠ 0 ∧ ∀ i, (x i = 0 ↔ y i = 0)
  · have h' : y ≠ 0 ∧ x ≠ 0 ∧ ∀ i, (y i = 0 ↔ x i = 0) :=
      ⟨h.2.1, h.1, fun i ↦ (h.2.2 i).symm⟩
    have hsub : ∀ i j, x i ≠ 0 → x j ≠ 0 →
        WithBot.unbotD 0 (untrop (x i / y i)) - WithBot.unbotD 0 (untrop (x j / y j)) =
          WithBot.unbotD 0 (untrop (y j / x j)) - WithBot.unbotD 0 (untrop (y i / x i)) := by
      intro i j hxi hxj
      have hyi : y i ≠ 0 := fun h0 ↦ hxi ((h.2.2 i).mpr h0)
      have hyj : y j ≠ 0 := fun h0 ↦ hxj ((h.2.2 j).mpr h0)
      rw [trop_sub_eq_unbotD_div hxi hyi, trop_sub_eq_unbotD_div hxj hyj,
        trop_sub_eq_unbotD_div hyj hxj, trop_sub_eq_unbotD_div hyi hxi]
      abel
    let dyx : ι → G := fun k ↦ WithBot.unbotD 0 (untrop (y k / x k))
    let dxy : ι → G := fun k ↦ WithBot.unbotD 0 (untrop (x k / y k))
    refine le_antisymm ?_ ?_
    · rw [tropHilbertEDist_eq_coe_of_support h'.1 h'.2.1 h'.2.2]
      refine tropHilbertEDist_le_coe h.1 h.2.1 h.2.2 fun i j hxi hxj ↦ ?_
      rw [hsub i j hxi hxj]
      have hyi : y i ≠ 0 := fun h0 ↦ hxi ((h.2.2 i).mpr h0)
      have hyj : y j ≠ 0 := fun h0 ↦ hxj ((h.2.2 j).mpr h0)
      exact sub_le_sub (Finset.le_sup' dyx (mem_tropActiveSupport.mpr hyj))
        (Finset.inf'_le dyx (mem_tropActiveSupport.mpr hyi))
    · rw [tropHilbertEDist_eq_coe_of_support h.1 h.2.1 h.2.2]
      refine tropHilbertEDist_le_coe h'.1 h'.2.1 h'.2.2 fun i j hyi hyj ↦ ?_
      have hxi : x i ≠ 0 := fun h0 ↦ hyi ((h.2.2 i).mp h0)
      have hxj : x j ≠ 0 := fun h0 ↦ hyj ((h.2.2 j).mp h0)
      rw [← hsub j i hxj hxi]
      exact sub_le_sub (Finset.le_sup' dxy (mem_tropActiveSupport.mpr hxj))
        (Finset.inf'_le dxy (mem_tropActiveSupport.mpr hxi))
  · have h' : ¬ (y ≠ 0 ∧ x ≠ 0 ∧ ∀ i, (y i = 0 ↔ x i = 0)) := fun h1 ↦
      h ⟨h1.2.1, h1.1, fun i ↦ (h1.2.2 i).symm⟩
    rw [tropHilbertEDist_eq_top_of_not h, tropHilbertEDist_eq_top_of_not h']

/-- Triangle inequality for `tropHilbertEDist`. -/
theorem tropHilbertEDist_triangle (x y z : ι → MaxTropical (WithBot G)) :
    tropHilbertEDist x z ≤ tropHilbertEDist x y + tropHilbertEDist y z := by
  classical
  by_cases hxy : x ≠ 0 ∧ y ≠ 0 ∧ ∀ i, (x i = 0 ↔ y i = 0)
  · by_cases hyz : y ≠ 0 ∧ z ≠ 0 ∧ ∀ i, (y i = 0 ↔ z i = 0)
    · have hxz : x ≠ 0 ∧ z ≠ 0 ∧ ∀ i, (x i = 0 ↔ z i = 0) :=
        ⟨hxy.1, hyz.2.1, fun i ↦ (hxy.2.2 i).trans (hyz.2.2 i)⟩
      let dxy : ι → G := fun k ↦ WithBot.unbotD 0 (untrop (x k / y k))
      let dyz : ι → G := fun k ↦ WithBot.unbotD 0 (untrop (y k / z k))
      rw [tropHilbertEDist_eq_coe_of_support hxy.1 hxy.2.1 hxy.2.2,
        tropHilbertEDist_eq_coe_of_support hyz.1 hyz.2.1 hyz.2.2, ← WithTop.coe_add]
      refine tropHilbertEDist_le_coe hxz.1 hxz.2.1 hxz.2.2 fun i j hxi hxj ↦ ?_
      have hyi : y i ≠ 0 := fun h0 ↦ hxi ((hxy.2.2 i).mpr h0)
      have hyj : y j ≠ 0 := fun h0 ↦ hxj ((hxy.2.2 j).mpr h0)
      have hzi : z i ≠ 0 := fun h0 ↦ hyi ((hyz.2.2 i).mpr h0)
      have hzj : z j ≠ 0 := fun h0 ↦ hyj ((hyz.2.2 j).mpr h0)
      have hid : WithBot.unbotD 0 (untrop (x i / z i)) - WithBot.unbotD 0 (untrop (x j / z j)) =
          (dxy i - dxy j) + (dyz i - dyz j) := by
        dsimp only [dxy, dyz]
        rw [trop_sub_eq_unbotD_div hxi hzi, trop_sub_eq_unbotD_div hxj hzj,
          trop_sub_eq_unbotD_div hxi hyi, trop_sub_eq_unbotD_div hxj hyj,
          trop_sub_eq_unbotD_div hyi hzi, trop_sub_eq_unbotD_div hyj hzj]
        abel
      rw [hid]
      exact add_le_add
        (sub_le_sub (Finset.le_sup' dxy (mem_tropActiveSupport.mpr hxi))
          (Finset.inf'_le dxy (mem_tropActiveSupport.mpr hxj)))
        (sub_le_sub (Finset.le_sup' dyz (mem_tropActiveSupport.mpr hyi))
          (Finset.inf'_le dyz (mem_tropActiveSupport.mpr hyj)))
    · rw [tropHilbertEDist_eq_top_of_not hyz, WithTop.add_top]
      exact le_top
  · rw [tropHilbertEDist_eq_top_of_not hxy, WithTop.top_add]
    exact le_top

/-- Projective invariance under tropical scalar multiplication on the left. -/
@[simp]
theorem tropHilbertEDist_mul_const_left (c : G) (x y : ι → MaxTropical (WithBot G)) :
    tropHilbertEDist (fun i ↦ trop (c : WithBot G) * x i) y = tropHilbertEDist x y := by
  classical
  have hne_iff : ∀ i, (trop (c : WithBot G) * x i = 0 ↔ x i = 0) := fun i ↦ by
    simp [trop_coe_ne_zero]
  have hx_iff : (fun i ↦ trop (c : WithBot G) * x i) ≠ 0 ↔ x ≠ 0 := by
    constructor
    · intro h h0; apply h; ext i; simp [h0]
    · intro h h0; apply h; ext i; exact (hne_iff i).mp (congrFun h0 i)
  by_cases h : x ≠ 0 ∧ y ≠ 0 ∧ ∀ i, (x i = 0 ↔ y i = 0)
  · have hc : (fun i ↦ trop (c : WithBot G) * x i) ≠ 0 ∧ y ≠ 0 ∧
        ∀ i, (trop (c : WithBot G) * x i = 0 ↔ y i = 0) :=
      ⟨hx_iff.mpr h.1, h.2.1, fun i ↦ (hne_iff i).trans (h.2.2 i)⟩
    have hdiff_eq : ∀ i j, x i ≠ 0 → x j ≠ 0 →
        WithBot.unbotD 0 (untrop ((trop (c : WithBot G) * x i) / y i)) -
          WithBot.unbotD 0 (untrop ((trop (c : WithBot G) * x j) / y j)) =
          WithBot.unbotD 0 (untrop (x i / y i)) - WithBot.unbotD 0 (untrop (x j / y j)) := by
      intro i j hxi hxj
      have hci : trop (c : WithBot G) * x i ≠ 0 := (hne_iff i).not.mpr hxi
      have hcj : trop (c : WithBot G) * x j ≠ 0 := (hne_iff j).not.mpr hxj
      have hyi : y i ≠ 0 := fun h0 ↦ hxi ((h.2.2 i).mpr h0)
      have hyj : y j ≠ 0 := fun h0 ↦ hxj ((h.2.2 j).mpr h0)
      rw [trop_sub_eq_unbotD_div hci hyi, trop_sub_eq_unbotD_div hcj hyj,
        trop_sub_eq_unbotD_div hxi hyi, trop_sub_eq_unbotD_div hxj hyj,
        unbotD_mul_trop_coe c hxi, unbotD_mul_trop_coe c hxj]
      abel
    let dxy : ι → G := fun k ↦ WithBot.unbotD 0 (untrop (x k / y k))
    let dcy : ι → G := fun k ↦ WithBot.unbotD 0 (untrop ((trop (c : WithBot G) * x k) / y k))
    refine le_antisymm ?_ ?_
    · rw [tropHilbertEDist_eq_coe_of_support h.1 h.2.1 h.2.2]
      refine tropHilbertEDist_le_coe hc.1 hc.2.1 hc.2.2 fun i j hci hcj ↦ ?_
      have hxi : x i ≠ 0 := (hne_iff i).not.mp hci
      have hxj : x j ≠ 0 := (hne_iff j).not.mp hcj
      rw [hdiff_eq i j hxi hxj]
      exact sub_le_sub (Finset.le_sup' dxy (mem_tropActiveSupport.mpr hxi))
        (Finset.inf'_le dxy (mem_tropActiveSupport.mpr hxj))
    · rw [tropHilbertEDist_eq_coe_of_support hc.1 hc.2.1 hc.2.2]
      refine tropHilbertEDist_le_coe h.1 h.2.1 h.2.2 fun i j hxi hxj ↦ ?_
      have hci : trop (c : WithBot G) * x i ≠ 0 := (hne_iff i).not.mpr hxi
      have hcj : trop (c : WithBot G) * x j ≠ 0 := (hne_iff j).not.mpr hxj
      rw [← hdiff_eq i j hxi hxj]
      exact sub_le_sub (Finset.le_sup' dcy (mem_tropActiveSupport.mpr hci))
        (Finset.inf'_le dcy (mem_tropActiveSupport.mpr hcj))
  · have hnot : ¬ ((fun i ↦ trop (c : WithBot G) * x i) ≠ 0 ∧ y ≠ 0 ∧
        ∀ i, (trop (c : WithBot G) * x i = 0 ↔ y i = 0)) := fun h1 ↦
      h ⟨hx_iff.mp h1.1, h1.2.1, fun i ↦ (hne_iff i).symm.trans (h1.2.2 i)⟩
    rw [tropHilbertEDist_eq_top_of_not hnot, tropHilbertEDist_eq_top_of_not h]

/-- Projective invariance under tropical scalar multiplication on the right. -/
@[simp]
theorem tropHilbertEDist_mul_const_right (c : G) (x y : ι → MaxTropical (WithBot G)) :
    tropHilbertEDist x (fun i ↦ trop (c : WithBot G) * y i) = tropHilbertEDist x y := by
  rw [tropHilbertEDist_comm, tropHilbertEDist_mul_const_left, tropHilbertEDist_comm]

/-- `tropHilbertEDist x y = 0` on nonzero vectors holds if and only if they are projectively
equivalent. -/
theorem tropHilbertEDist_eq_zero_iff {x y : ι → MaxTropical (WithBot G)} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    tropHilbertEDist x y = 0 ↔ ∃ c : G, ∀ i, y i = trop (c : WithBot G) * x i := by
  constructor
  · intro h
    by_cases hsupp : ∀ i, (x i = 0 ↔ y i = 0)
    · obtain ⟨i₀, hi₀S⟩ := tropActiveSupport_nonempty hx
      have hxi₀ : x i₀ ≠ 0 := mem_tropActiveSupport.mp hi₀S
      have hyi₀ : y i₀ ≠ 0 := fun h0 ↦ hxi₀ ((hsupp i₀).mpr h0)
      set c : G := WithBot.unbotD 0 (untrop (y i₀)) - WithBot.unbotD 0 (untrop (x i₀))
      refine ⟨c, fun i ↦ ?_⟩
      by_cases hxi : x i = 0
      · have hyi : y i = 0 := (hsupp i).mp hxi
        rw [hxi, hyi, mul_zero]
      · have hyi : y i ≠ 0 := fun h0 ↦ hxi ((hsupp i).mpr h0)
        have hle_top : tropHilbertEDist x y ≤ ((0 : G) : WithTop G) := h.le
        rw [tropHilbertEDist_eq_coe_of_support hx hy hsupp, WithTop.coe_le_coe] at hle_top
        let dxy : ι → G := fun k ↦ WithBot.unbotD 0 (untrop (x k / y k))
        have hdiff₁ : dxy i - dxy i₀ ≤ 0 :=
          (sub_le_sub (Finset.le_sup' dxy (mem_tropActiveSupport.mpr hxi))
            (Finset.inf'_le dxy hi₀S)).trans hle_top
        have hdiff₂ : dxy i₀ - dxy i ≤ 0 :=
          (sub_le_sub (Finset.le_sup' dxy hi₀S)
            (Finset.inf'_le dxy (mem_tropActiveSupport.mpr hxi))).trans hle_top
        have hdiv : dxy i = dxy i₀ := le_antisymm (sub_nonpos.mp hdiff₁) (sub_nonpos.mp hdiff₂)
        dsimp only [dxy] at hdiv
        rw [trop_sub_eq_unbotD_div hxi hyi, trop_sub_eq_unbotD_div hxi₀ hyi₀] at hdiv
        have hdiv' : WithBot.unbotD 0 (untrop (y i)) - WithBot.unbotD 0 (untrop (x i)) = c := by
          have := congrArg Neg.neg hdiv
          simpa [neg_sub, c] using this
        have hy_coord : WithBot.unbotD 0 (untrop (y i)) =
            c + WithBot.unbotD 0 (untrop (x i)) := by
          rw [← hdiv']
          abel
        rw [eq_trop_unbotD hyi, eq_trop_unbotD hxi, hy_coord, trop_coe_mul_trop_coe]
    · exfalso
      have hnot : ¬ (x ≠ 0 ∧ y ≠ 0 ∧ ∀ i, (x i = 0 ↔ y i = 0)) := fun h1 ↦ hsupp h1.2.2
      have htop : tropHilbertEDist x y = ⊤ := tropHilbertEDist_eq_top_of_not hnot
      rw [h] at htop
      exact WithTop.zero_ne_top htop
  · rintro ⟨c, hc⟩
    have hy_eq : y = fun i ↦ trop (c : WithBot G) * x i := funext hc
    rw [hy_eq, tropHilbertEDist_mul_const_right, tropHilbertEDist_self hx]

/-- On finite vectors `x y : ι → G` with `[Nonempty ι]`, `tropHilbertEDist` agrees with
`tropHilbertDist`. -/
theorem tropHilbertEDist_trop_coe [Nonempty ι] (x y : ι → G) :
    tropHilbertEDist (fun i ↦ trop (x i : WithBot G)) (fun i ↦ trop (y i : WithBot G)) =
      ((tropHilbertDist x y : G) : WithTop G) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hx : (fun i ↦ trop (x i : WithBot G)) ≠ 0 := fun h ↦
    trop_coe_ne_zero (x i₀) (congrFun h i₀)
  have hy : (fun i ↦ trop (y i : WithBot G)) ≠ 0 := fun h ↦
    trop_coe_ne_zero (y i₀) (congrFun h i₀)
  have hsupp : ∀ i, (trop (x i : WithBot G) = 0 ↔ trop (y i : WithBot G) = 0) := fun i ↦ by
    simp [trop_coe_ne_zero]
  rw [tropHilbertEDist_eq_coe_of_support hx hy hsupp, WithTop.coe_eq_coe]
  have hS : tropActiveSupport (fun i ↦ trop (x i : WithBot G)) = Finset.univ := by
    ext i; simp [mem_tropActiveSupport, trop_coe_ne_zero]
  have hd : (fun i ↦ WithBot.unbotD 0 (untrop (trop (x i : WithBot G) / trop (y i : WithBot G)))) =
      fun i ↦ x i - y i := funext fun i ↦ by
    rw [trop_coe_div_trop_coe, unbotD_trop_coe]
  simp only [hS, hd, tropHilbertDist_def]

end ExtendedHilbertMetric

end MaxTropical

/-! ### Non-Expansiveness of Max-Plus Linear Maps -/

namespace Matrix

open MaxTropical

section NonExpansive

variable {ι κ G : Type*} [Fintype ι] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma le_sub_of_sub_le_left {a b c : G} (h : c ≤ a - b) : b ≤ a - c := by
  have h1 : c + b ≤ a := le_sub_iff_add_le.mp h
  exact le_sub_iff_add_le.mpr (add_comm c b ▸ h1)

/-- Finite max-plus matrix-vector multiplication is $1$-Lipschitz for
`MaxTropical.tropHilbertDist`. -/
theorem tropHilbertDist_mulVec_le [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : Matrix κ ι G) (x y : ι → G) :
    tropHilbertDist
        (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j + x j))
        (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j + y j)) ≤
      tropHilbertDist x y := by
  refine tropHilbertDist_le fun i i' ↦ ?_
  set Mx := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k - y k)
  set mx := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ x k - y k)
  have h1 : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j + x j) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j + y j) + Mx := by
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hdiff : x j - y j ≤ Mx := Finset.le_sup' (fun k ↦ x k - y k) hj
    have hxj : x j ≤ y j + Mx := sub_le_iff_le_add'.mp hdiff
    calc
      A i j + x j ≤ A i j + (y j + Mx) := add_le_add_right hxj (A i j)
      _ = (A i j + y j) + Mx := (add_assoc _ _ _).symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ A i k + y k) + Mx :=
        add_le_add_left (Finset.le_sup' (fun k ↦ A i k + y k) hj) Mx
  have h2 : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i' j + y j) + mx ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i' j + x j) := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i' j + y j) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i' j + x j) - mx := by
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hdiff : mx ≤ x j - y j := Finset.inf'_le (fun k ↦ x k - y k) hj
      have hyj : y j ≤ x j - mx := le_sub_of_sub_le_left hdiff
      calc
        A i' j + y j ≤ A i' j + (x j - mx) := add_le_add_right hyj (A i' j)
        _ = (A i' j + x j) - mx := by abel
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ A i' k + x k) - mx :=
          sub_le_sub_right (Finset.le_sup' (fun k ↦ A i' k + x k) hj) mx
    exact add_le_of_le_sub_right hsup
  have hsub1 : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j + x j) -
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j + y j) ≤ Mx :=
    sub_le_iff_le_add'.mpr h1
  have hsub2 : mx ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i' j + x j) -
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i' j + y j) :=
    le_sub_iff_add_le'.mpr h2
  exact (sub_le_sub hsub1 hsub2).trans (le_refl (Mx - mx))

private lemma mulVec_apply_eq_zero_iff {A : Matrix κ ι (MaxTropical (WithBot G))}
    {z : ι → MaxTropical (WithBot G)} (i : κ) :
    (A *ᵥ z) i = 0 ↔ ∀ j, A i j = 0 ∨ z j = 0 := by
  classical
  simp only [mulVec, dotProduct]
  constructor
  · intro h j
    have hle : A i j * z j ≤ (0 : MaxTropical (WithBot G)) := by
      have hsup : ∑ k, A i k * z k = 0 := h
      rw [← hsup]
      have : A i j * z j + ∑ k, A i k * z k = ∑ k, A i k * z k := by
        have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ A i k * z k) (Finset.mem_univ j)
        rw [← h1, ← add_assoc, add_self]
      exact add_eq_right_iff.mp this
    have h0 : A i j * z j = 0 :=
      le_antisymm hle (by change untrop (0 : MaxTropical (WithBot G)) ≤ untrop (A i j * z j); simp)
    exact mul_eq_zero_iff.mp h0
  · intro h
    exact Finset.sum_eq_zero fun j _ ↦ by
      rcases h j with (hj | hj) <;> simp [hj]

omit [Fintype ι] [AddCommGroup G] [IsOrderedAddMonoid G] in
private lemma finset_sum_eq_sup' {f : ι → MaxTropical (WithBot G)} {T : Finset ι}
    (hT : T.Nonempty) :
    ∑ j ∈ T, f j = T.sup' hT f := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, ih, Finset.sup'_cons]
    rfl

private lemma mulVec_apply_eq_sup' {A : Matrix κ ι (MaxTropical (WithBot G))}
    {z : ι → MaxTropical (WithBot G)} (i : κ) {T : Finset ι} (hT : T.Nonempty)
    (hsupp : ∀ j, j ∈ T ↔ A i j * z j ≠ 0) :
    WithBot.unbotD 0 (untrop ((A *ᵥ z) i)) =
      T.sup' hT (fun j ↦ WithBot.unbotD 0 (untrop (A i j)) + WithBot.unbotD 0 (untrop (z j))) := by
  classical
  have hsum : (A *ᵥ z) i = T.sup' hT (fun j ↦ A i j * z j) := by
    simp only [mulVec, dotProduct]
    have hfilter : ∑ j, A i j * z j = ∑ j ∈ T, A i j * z j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_
      exact not_not.mp fun hne ↦ hjT ((hsupp j).mpr hne)
    rw [hfilter, finset_sum_eq_sup' hT]
  obtain ⟨j₀, hj₀T, hj₀⟩ := Finset.exists_mem_eq_sup' hT (fun j ↦ A i j * z j)
  have hAz₀ : A i j₀ * z j₀ ≠ 0 := (hsupp j₀).mp hj₀T
  have hA₀ : A i j₀ ≠ 0 := fun h0 ↦ hAz₀ (by simp [h0])
  have hz₀ : z j₀ ≠ 0 := fun h0 ↦ hAz₀ (by simp [h0])
  have hle : ∀ j ∈ T,
      WithBot.unbotD 0 (untrop (A i j)) + WithBot.unbotD 0 (untrop (z j)) ≤
        WithBot.unbotD 0 (untrop (A i j₀)) + WithBot.unbotD 0 (untrop (z j₀)) := fun j hj ↦ by
    have hAz : A i j * z j ≠ 0 := (hsupp j).mp hj
    have hA : A i j ≠ 0 := fun h0 ↦ hAz (by simp [h0])
    have hz : z j ≠ 0 := fun h0 ↦ hAz (by simp [h0])
    have hle' : A i j * z j ≤ A i j₀ * z j₀ := hj₀ ▸ Finset.le_sup' (fun k ↦ A i k * z k) hj
    rw [← trop_coe_le_iff, ← trop_coe_mul_trop_coe, ← trop_coe_mul_trop_coe,
      ← eq_trop_unbotD hA, ← eq_trop_unbotD hz, ← eq_trop_unbotD hA₀, ← eq_trop_unbotD hz₀]
    exact hle'
  have hsup' : T.sup' hT (fun j ↦
      WithBot.unbotD 0 (untrop (A i j)) + WithBot.unbotD 0 (untrop (z j))) =
      WithBot.unbotD 0 (untrop (A i j₀)) + WithBot.unbotD 0 (untrop (z j₀)) :=
    le_antisymm (Finset.sup'_le hT _ hle) (Finset.le_sup' (fun j ↦
      WithBot.unbotD 0 (untrop (A i j)) + WithBot.unbotD 0 (untrop (z j))) hj₀T)
  have hprod : A i j₀ * z j₀ =
      trop ((WithBot.unbotD 0 (untrop (A i j₀)) +
        WithBot.unbotD 0 (untrop (z j₀)) : G) : WithBot G) := by
    conv_lhs => rw [eq_trop_unbotD hA₀, eq_trop_unbotD hz₀, trop_coe_mul_trop_coe]
  rw [hsup', hsum, hj₀, hprod, unbotD_trop_coe]

/-- Tropical linear maps over `MaxTropical (WithBot G)` are $1$-Lipschitz under
`MaxTropical.tropHilbertEDist`. -/
theorem tropHilbertEDist_mulVec_le [Fintype κ] {A : Matrix κ ι (MaxTropical (WithBot G))}
    {x y : ι → MaxTropical (WithBot G)} (hx : A *ᵥ x ≠ 0) :
    tropHilbertEDist (A *ᵥ x) (A *ᵥ y) ≤ tropHilbertEDist x y := by
  classical
  by_cases hxy : x ≠ 0 ∧ y ≠ 0 ∧ ∀ j, (x j = 0 ↔ y j = 0)
  · have hAx_supp : ∀ i, ((A *ᵥ x) i = 0 ↔ (A *ᵥ y) i = 0) := fun i ↦ by
      rw [mulVec_apply_eq_zero_iff, mulVec_apply_eq_zero_iff]
      constructor
      · intro h j
        rcases h j with hA | hxj
        · exact Or.inl hA
        · exact Or.inr ((hxy.2.2 j).mp hxj)
      · intro h j
        rcases h j with hA | hyj
        · exact Or.inl hA
        · exact Or.inr ((hxy.2.2 j).mpr hyj)
    have hy : A *ᵥ y ≠ 0 := fun h0 ↦ hx (funext fun i ↦ (hAx_supp i).mpr (congrFun h0 i))
    have hSx : (Finset.univ.filter (fun j ↦ x j ≠ 0)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hxy.1
      ext j
      have hj : j ∉ Finset.univ.filter (fun j ↦ x j ≠ 0) := h ▸ Finset.notMem_empty j
      simpa using hj
    set S := Finset.univ.filter (fun j ↦ x j ≠ 0)
    have hS_eq : tropActiveSupport x = S := by ext j; simp [mem_tropActiveSupport, S]
    have hS_mem : ∀ j, j ∈ S ↔ x j ≠ 0 := fun j ↦ by simp [S]
    let dxy : ι → G := fun j ↦ WithBot.unbotD 0 (untrop (x j / y j))
    set Mx := S.sup' hSx dxy
    set mx := S.inf' hSx dxy
    have hdist : tropHilbertEDist x y = ((Mx - mx : G) : WithTop G) := by
      rw [tropHilbertEDist_eq_coe_of_support hxy.1 hxy.2.1 hxy.2.2]
      simp [Mx, mx, dxy, hS_eq]
    rw [hdist]
    refine tropHilbertEDist_le_coe hx hy hAx_supp fun i i' hAxi hAxi' ↦ ?_
    have hAyi : (A *ᵥ y) i ≠ 0 := fun h0 ↦ hAxi ((hAx_supp i).mpr h0)
    have hAyi' : (A *ᵥ y) i' ≠ 0 := fun h0 ↦ hAxi' ((hAx_supp i').mpr h0)
    have hTi : (Finset.univ.filter (fun j ↦ A i j * x j ≠ 0)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hAxi
      rw [mulVec_apply_eq_zero_iff]
      intro j
      have hj : j ∉ Finset.univ.filter (fun j ↦ A i j * x j ≠ 0) := h ▸ Finset.notMem_empty j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact mul_eq_zero_iff.mp hj
    have hTi' : (Finset.univ.filter (fun j ↦ A i' j * x j ≠ 0)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hAxi'
      rw [mulVec_apply_eq_zero_iff]
      intro j
      have hj : j ∉ Finset.univ.filter (fun j ↦ A i' j * x j ≠ 0) := h ▸ Finset.notMem_empty j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact mul_eq_zero_iff.mp hj
    set Ti := Finset.univ.filter (fun j ↦ A i j * x j ≠ 0)
    set Ti' := Finset.univ.filter (fun j ↦ A i' j * x j ≠ 0)
    have hTi_x : ∀ j, j ∈ Ti ↔ A i j * x j ≠ 0 := fun j ↦ by simp [Ti]
    have hTi_y : ∀ j, j ∈ Ti ↔ A i j * y j ≠ 0 := fun j ↦ by
      simp only [Ti, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, mul_eq_zero_iff,
        hxy.2.2 j]
    have hTi'_x : ∀ j, j ∈ Ti' ↔ A i' j * x j ≠ 0 := fun j ↦ by simp [Ti']
    have hTi'_y : ∀ j, j ∈ Ti' ↔ A i' j * y j ≠ 0 := fun j ↦ by
      simp only [Ti', Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, mul_eq_zero_iff,
        hxy.2.2 j]
    have hAx_i := mulVec_apply_eq_sup' i hTi hTi_x
    have hAy_i := mulVec_apply_eq_sup' i hTi hTi_y
    have hAx_i' := mulVec_apply_eq_sup' i' hTi' hTi'_x
    have hAy_i' := mulVec_apply_eq_sup' i' hTi' hTi'_y
    have hup : WithBot.unbotD 0 (untrop ((A *ᵥ x) i)) ≤
        WithBot.unbotD 0 (untrop ((A *ᵥ y) i)) + Mx := by
      rw [hAx_i, hAy_i]
      refine Finset.sup'_le hTi _ fun j hj ↦ ?_
      have hjx : x j ≠ 0 := fun h0 ↦ (hTi_x j).mp hj (by simp [h0])
      have hjy : y j ≠ 0 := fun h0 ↦ hjx ((hxy.2.2 j).mpr h0)
      have hdiff : WithBot.unbotD 0 (untrop (x j)) - WithBot.unbotD 0 (untrop (y j)) ≤ Mx := by
        rw [← trop_sub_eq_unbotD_div hjx hjy]
        exact Finset.le_sup' dxy ((hS_mem j).mpr hjx)
      have hxj_le : WithBot.unbotD 0 (untrop (x j)) ≤
          WithBot.unbotD 0 (untrop (y j)) + Mx :=
        sub_le_iff_le_add'.mp hdiff
      calc
        WithBot.unbotD 0 (untrop (A i j)) + WithBot.unbotD 0 (untrop (x j))
            ≤ WithBot.unbotD 0 (untrop (A i j)) +
                (WithBot.unbotD 0 (untrop (y j)) + Mx) := add_le_add_right hxj_le _
        _ = (WithBot.unbotD 0 (untrop (A i j)) + WithBot.unbotD 0 (untrop (y j))) + Mx :=
          (add_assoc _ _ _).symm
        _ ≤ Ti.sup' hTi (fun k ↦
              WithBot.unbotD 0 (untrop (A i k)) + WithBot.unbotD 0 (untrop (y k))) + Mx :=
          add_le_add_left (Finset.le_sup' (fun k ↦
            WithBot.unbotD 0 (untrop (A i k)) + WithBot.unbotD 0 (untrop (y k))) hj) Mx
    have hlow : WithBot.unbotD 0 (untrop ((A *ᵥ y) i')) + mx ≤
        WithBot.unbotD 0 (untrop ((A *ᵥ x) i')) := by
      rw [hAx_i', hAy_i']
      refine add_le_of_le_sub_right ?_
      refine Finset.sup'_le hTi' _ fun j hj ↦ ?_
      have hjx : x j ≠ 0 := fun h0 ↦ (hTi'_x j).mp hj (by simp [h0])
      have hjy : y j ≠ 0 := fun h0 ↦ hjx ((hxy.2.2 j).mpr h0)
      have hdiff : mx ≤ WithBot.unbotD 0 (untrop (x j)) - WithBot.unbotD 0 (untrop (y j)) := by
        rw [← trop_sub_eq_unbotD_div hjx hjy]
        exact Finset.inf'_le dxy ((hS_mem j).mpr hjx)
      have hyj_le : WithBot.unbotD 0 (untrop (y j)) ≤
          WithBot.unbotD 0 (untrop (x j)) - mx :=
        le_sub_of_sub_le_left hdiff
      calc
        WithBot.unbotD 0 (untrop (A i' j)) + WithBot.unbotD 0 (untrop (y j))
            ≤ WithBot.unbotD 0 (untrop (A i' j)) +
                (WithBot.unbotD 0 (untrop (x j)) - mx) := add_le_add_right hyj_le _
        _ = (WithBot.unbotD 0 (untrop (A i' j)) + WithBot.unbotD 0 (untrop (x j))) - mx := by
          abel
        _ ≤ Ti'.sup' hTi' (fun k ↦
              WithBot.unbotD 0 (untrop (A i' k)) + WithBot.unbotD 0 (untrop (x k))) - mx :=
          sub_le_sub_right (Finset.le_sup' (fun k ↦
            WithBot.unbotD 0 (untrop (A i' k)) + WithBot.unbotD 0 (untrop (x k))) hj) mx
    rw [trop_sub_eq_unbotD_div hAxi hAyi, trop_sub_eq_unbotD_div hAxi' hAyi']
    have hsub1 : WithBot.unbotD 0 (untrop ((A *ᵥ x) i)) -
        WithBot.unbotD 0 (untrop ((A *ᵥ y) i)) ≤ Mx :=
      sub_le_iff_le_add'.mpr hup
    have hsub2 : mx ≤ WithBot.unbotD 0 (untrop ((A *ᵥ x) i')) -
        WithBot.unbotD 0 (untrop ((A *ᵥ y) i')) :=
      le_sub_iff_add_le'.mpr hlow
    exact sub_le_sub hsub1 hsub2
  · rw [tropHilbertEDist_eq_top_of_not hxy]
    exact le_top

end NonExpansive

end Matrix

/-! ### Nontrivial Concrete Witnesses -/

namespace MaxTropical

/-- Strict contraction witness: the `2 × 2` real max-plus matrix `[[0, 0], [0, 1]]` strictly
contracts `tropHilbertDist (0, 2) (0, 0) = 2` to `tropHilbertDist (2, 3) (0, 1) = 0`. -/
theorem exists_tropHilbertDist_strict_contraction :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ),
      tropHilbertDist
          (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j + x j))
          (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j + y j)) <
        tropHilbertDist x y := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let x : Fin 2 → ℝ := ![0, 2]
  let y : Fin 2 → ℝ := ![0, 0]
  refine ⟨A, x, y, ?_⟩
  have hxy : tropHilbertDist x y = 2 := by
    rw [tropHilbertDist_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) = 2 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i <;> norm_num [x, y]
      · have h := Finset.le_sup' (fun i ↦ x i - y i) (Finset.mem_univ (1 : Fin 2))
        have hv : x 1 - y 1 = 2 := by norm_num [x, y]
        linarith
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) = 0 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
      · have h := Finset.inf'_le (fun i ↦ x i - y i) (Finset.mem_univ (0 : Fin 2))
        have hv : x 0 - y 0 = 0 := by norm_num [x, y]
        linarith
      · fin_cases i <;> norm_num [x, y]
    rw [hsup, hinf]
    norm_num
  have hAx : (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j + x j)) = ![2, 3] := by
    ext i
    fin_cases i
    · refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j <;> norm_num [A, x]
      · have h := Finset.le_sup' (fun j ↦ A 0 j + x j) (Finset.mem_univ (1 : Fin 2))
        have hv : A 0 1 + x 1 = 2 := by norm_num [A, x]
        change (2 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A 0 j + x j)
        exact hv ▸ h
    · refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j <;> norm_num [A, x]
      · have h := Finset.le_sup' (fun j ↦ A 1 j + x j) (Finset.mem_univ (1 : Fin 2))
        have hv : A 1 1 + x 1 = 3 := by norm_num [A, x]
        change (3 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A 1 j + x j)
        exact hv ▸ h
  have hAy : (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j + y j)) = ![0, 1] := by
    ext i
    fin_cases i
    · refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j <;> norm_num [A, y]
      · have h := Finset.le_sup' (fun j ↦ A 0 j + y j) (Finset.mem_univ (0 : Fin 2))
        have hv : A 0 0 + y 0 = 0 := by norm_num [A, y]
        change (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A 0 j + y j)
        exact hv ▸ h
    · refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j <;> norm_num [A, y]
      · have h := Finset.le_sup' (fun j ↦ A 1 j + y j) (Finset.mem_univ (1 : Fin 2))
        have hv : A 1 1 + y 1 = 1 := by norm_num [A, y]
        change (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A 1 j + y j)
        exact hv ▸ h
  rw [hAx, hAy, hxy]
  have h0 : tropHilbertDist (![2, 3] : Fin 2 → ℝ) ![0, 1] = 0 := by
    rw [tropHilbertDist_eq_zero_iff]
    refine ⟨2, fun i ↦ ?_⟩
    fin_cases i <;> norm_num
  rw [h0]
  norm_num

/-- Nonzero support sensitivity and projective vanishing witness in
`Fin 3 → MaxTropical (WithBot ℝ)`: vectors with differing supports have distance `⊤`, whereas
uniformly shifted vectors have distance `0`. -/
theorem exists_tropHilbertEDist_top_and_zero_witness :
    ∃ (x y z : Fin 3 → MaxTropical (WithBot ℝ)),
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      tropHilbertEDist x y = ⊤ ∧
      tropHilbertEDist x z = 0 ∧ x ≠ z := by
  let x : Fin 3 → MaxTropical (WithBot ℝ) := ![1, trop (2 : WithBot ℝ), 0]
  let y : Fin 3 → MaxTropical (WithBot ℝ) := ![1, 0, 0]
  let z : Fin 3 → MaxTropical (WithBot ℝ) := ![trop (3 : WithBot ℝ), trop (5 : WithBot ℝ), 0]
  have hx : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hy : y ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hz : z ≠ 0 := fun h ↦ trop_coe_ne_zero (3 : ℝ) (congrFun h 0)
  refine ⟨x, y, z, hx, hy, hz, ?_, ?_, ?_⟩
  · refine tropHilbertEDist_eq_top_of_exists_ne_support ⟨1, ?_⟩
    change (trop ((2 : ℝ) : WithBot ℝ) = 0) ≠ ((0 : MaxTropical (WithBot ℝ)) = 0)
    simp only [ne_eq, eq_iff_iff, iff_true]
    exact trop_coe_ne_zero (2 : ℝ)
  · rw [tropHilbertEDist_eq_zero_iff hx hz]
    refine ⟨3, fun i ↦ ?_⟩
    fin_cases i
    · simp [x, z]
    · change trop ((5 : ℝ) : WithBot ℝ) = trop ((3 : ℝ) : WithBot ℝ) * trop ((2 : ℝ) : WithBot ℝ)
      rw [trop_coe_mul_trop_coe]
      norm_num
    · simp [x, z]
  · intro h
    have h0 := congrFun h 0
    change (1 : MaxTropical (WithBot ℝ)) = trop ((3 : ℝ) : WithBot ℝ) at h0
    rw [← trop_zero, trop_inj_iff] at h0
    have h0' : (0 : ℝ) = 3 := WithBot.coe_inj.mp h0
    norm_num at h0'

/-- Nonzero partial-support finite-distance witness in `Fin 3 → MaxTropical (WithBot ℝ)`:
`![1, trop 2, 0]` and `![1, trop 5, 0]` share partial support `{0, 1}` and have finite extended
tropical Hilbert distance `3` (`≠ 0`, `< ⊤`). -/
theorem exists_tropHilbertEDist_partial_support_witness :
    ∃ (x y : Fin 3 → MaxTropical (WithBot ℝ)),
      x ≠ 0 ∧ y ≠ 0 ∧ x 2 = 0 ∧ y 2 = 0 ∧
      tropHilbertEDist x y = ((3 : ℝ) : WithTop ℝ) ∧
      tropHilbertEDist x y ≠ 0 ∧ tropHilbertEDist x y ≠ ⊤ := by
  let x : Fin 3 → MaxTropical (WithBot ℝ) := ![1, trop ((2 : ℝ) : WithBot ℝ), 0]
  let y : Fin 3 → MaxTropical (WithBot ℝ) := ![1, trop ((5 : ℝ) : WithBot ℝ), 0]
  have hx : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hy : y ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have h2 : trop ((2 : ℝ) : WithBot ℝ) ≠ 0 := trop_coe_ne_zero (2 : ℝ)
  have h5 : trop ((5 : ℝ) : WithBot ℝ) ≠ 0 := trop_coe_ne_zero (5 : ℝ)
  have hsupp : ∀ i : Fin 3, (x i = 0 ↔ y i = 0) := fun i ↦ by
    fin_cases i
    · simp [x, y]
    · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h h5⟩
    · simp [x, y]
  have hS : tropActiveSupport x = ({0, 1} : Finset (Fin 3)) := by
    ext i
    fin_cases i
    · simp [mem_tropActiveSupport, x]
    · simp only [Fin.mk_one, Fin.isValue, mem_tropActiveSupport, ne_eq, Finset.mem_insert,
        one_ne_zero, Finset.mem_singleton, or_true, iff_true, x]
      exact h2
    · simp [mem_tropActiveSupport, x]
  have hd0 : WithBot.unbotD 0 (untrop (x 0 / y 0)) = (0 : ℝ) := by
    change WithBot.unbotD 0 (untrop ((1 : MaxTropical (WithBot ℝ)) / 1)) = (0 : ℝ)
    rw [div_one]
    rfl
  have hd1 : WithBot.unbotD 0 (untrop (x 1 / y 1)) = (-3 : ℝ) := by
    change WithBot.unbotD 0 (untrop (trop ((2 : ℝ) : WithBot ℝ) / trop ((5 : ℝ) : WithBot ℝ))) =
      (-3 : ℝ)
    rw [trop_coe_div_trop_coe, unbotD_trop_coe]
    norm_num
  have hdist : tropHilbertEDist x y = ((3 : ℝ) : WithTop ℝ) := by
    rw [tropHilbertEDist_eq_coe_of_support hx hy hsupp, WithTop.coe_eq_coe]
    set S := tropActiveSupport x
    have hS_ne : S.Nonempty := tropActiveSupport_nonempty hx
    let d : Fin 3 → ℝ := fun i ↦ WithBot.unbotD 0 (untrop (x i / y i))
    have h0S : (0 : Fin 3) ∈ S := by simp [S, hS]
    have h1S : (1 : Fin 3) ∈ S := by simp [S, hS]
    have hsup : S.sup' hS_ne d = 0 := by
      refine le_antisymm (Finset.sup'_le hS_ne d fun i hi ↦ ?_) ?_
      · have hi' : i ∈ ({0, 1} : Finset (Fin 3)) := by simpa [S, hS] using hi
        rcases Finset.mem_insert.mp hi' with rfl | hi1
        · exact hd0.le
        · rcases Finset.mem_singleton.mp hi1 with rfl
          change d 1 ≤ 0
          dsimp only [d]
          linarith [hd1]
      · exact hd0 ▸ Finset.le_sup' d h0S
    have hinf : S.inf' hS_ne d = -3 := by
      refine le_antisymm ?_ (Finset.le_inf' hS_ne d fun i hi ↦ ?_)
      · exact hd1 ▸ Finset.inf'_le d h1S
      · have hi' : i ∈ ({0, 1} : Finset (Fin 3)) := by simpa [S, hS] using hi
        rcases Finset.mem_insert.mp hi' with rfl | hi1
        · change -3 ≤ d 0
          dsimp only [d]
          linarith [hd0]
        · rcases Finset.mem_singleton.mp hi1 with rfl
          exact hd1.ge
    rw [hsup, hinf]
    norm_num
  refine ⟨x, y, hx, hy, rfl, rfl, hdist, ?_, ?_⟩
  · rw [hdist]
    change ((3 : ℝ) : WithTop ℝ) ≠ ((0 : ℝ) : WithTop ℝ)
    rw [ne_eq, WithTop.coe_eq_coe]
    norm_num
  · rw [hdist]
    exact WithTop.coe_ne_top

end MaxTropical
