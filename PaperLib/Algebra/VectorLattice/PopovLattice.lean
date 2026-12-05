module

public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive

import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-!
# Dedekind-Complete Vector Lattice of Popov and Uryson Operators and Order-Continuous Moduli

When `E` is a lattice-ordered abelian group (`[IsOrderedAddMonoid E]`) and `F` is a Dedekind
complete lattice-ordered abelian group (`[ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]`),
the spaces `PopovMap E F` ($P(E, F)$) and `UrysonMap E F` ($U(E, F)$) of Popov and abstract Uryson
operators form Dedekind complete vector lattices (Mazón–Segura and Pliev–Ramdane):

- $(T \vee S)(x) = \sup \{ T(y) + S(x - y) \mid y \sqsubseteq x \}$,
- $(T \wedge S)(x) = \inf \{ T(y) + S(x - y) \mid y \sqsubseteq x \}$,
- $T^+(x) = \sup \{ T(y) \mid y \sqsubseteq x \}$,
- $T^-(x) = -\inf \{ T(y) \mid y \sqsubseteq x \} = \sup \{ -T(y) \mid y \sqsubseteq x \}$,
- $\lvert T \rvert(x) = T^+(x) + T^-(x) \ge \lvert T(x) \rvert$.

Furthermore:
1. The canonical inclusions `UrysonMap.toPopov` and `UrysonMap.toPopovMap` preserve all finite
   lattice operations (`⊔`, `⊓`, `posPart`, `negPart`, `|·|`), and `UrysonMap E F` is an order-solid
   sublattice of `PopovMap E F` (`isOrderBounded_of_abs_le_uryson`).
2. **Mykhaylyuk–Popov theorem**: on a real vector lattice `E` with the principal projection property
   (`HasPrincipalProjectionProperty E`) into a Dedekind complete codomain `F`, if
   `T : PopovMap E F` is order continuous (`IsOrderContinuous (T : E → F)`), then `T⁺`, `T⁻`, `|T|`,
   and binary joins and meets of order-continuous Popov operators are order continuous, with
   immediate specialization to `UrysonMap E F`.

## Main declarations

- `VectorLattice.popovSup`, `VectorLattice.popovInf`, `VectorLattice.popovLattice`,
  `VectorLattice.popovSupSet`, `VectorLattice.popovInfSet`,
  `VectorLattice.popovConditionallyCompleteLattice`,
  `VectorLattice.PopovMap.sup_apply`, `VectorLattice.PopovMap.inf_apply`,
  `VectorLattice.PopovMap.posPart_apply`, `VectorLattice.PopovMap.negPart_apply`,
  `VectorLattice.PopovMap.abs_apply`, `VectorLattice.PopovMap.abs_apply_le_abs`,
  `VectorLattice.PopovMap.csSup_apply_of_directed`
- `VectorLattice.urysonSup`, `VectorLattice.urysonInf`, `VectorLattice.urysonLattice`,
  `VectorLattice.urysonSupSet`, `VectorLattice.urysonInfSet`,
  `VectorLattice.urysonConditionallyCompleteLattice`,
  `VectorLattice.UrysonMap.sup_apply`, `VectorLattice.UrysonMap.inf_apply`,
  `VectorLattice.UrysonMap.posPart_apply`, `VectorLattice.UrysonMap.negPart_apply`,
  `VectorLattice.UrysonMap.abs_apply`, `VectorLattice.UrysonMap.abs_apply_le_abs`,
  `VectorLattice.isOrderBounded_of_abs_le_uryson`,
  `VectorLattice.UrysonMap.toPopov_sup`, `VectorLattice.UrysonMap.toPopov_inf`,
  `VectorLattice.UrysonMap.toPopov_posPart`, `VectorLattice.UrysonMap.toPopov_negPart`,
  `VectorLattice.UrysonMap.toPopov_abs`, `VectorLattice.UrysonMap.toPopovMap_sup`,
  `VectorLattice.UrysonMap.toPopovMap_inf`, `VectorLattice.UrysonMap.toPopovMap_posPart`,
  `VectorLattice.UrysonMap.toPopovMap_negPart`, `VectorLattice.UrysonMap.toPopovMap_abs`
- `VectorLattice.PopovMap.isOrderContinuous_posPart`,
  `VectorLattice.PopovMap.isOrderContinuous_negPart`,
  `VectorLattice.PopovMap.isOrderContinuous_abs`,
  `VectorLattice.PopovMap.isOrderContinuous_sup`,
  `VectorLattice.PopovMap.isOrderContinuous_inf`,
  `VectorLattice.UrysonMap.isOrderContinuous_posPart`,
  `VectorLattice.UrysonMap.isOrderContinuous_negPart`,
  `VectorLattice.UrysonMap.isOrderContinuous_abs`,
  `VectorLattice.UrysonMap.isOrderContinuous_sup`,
  `VectorLattice.UrysonMap.isOrderContinuous_inf`
- `VectorLattice.idUrysonReal`, `VectorLattice.abs_idUrysonReal_apply`,
  `VectorLattice.abs_invPopovReal_apply`
-/

@[expose] public section

open scoped Pointwise

namespace VectorLattice

open PaperLib.VectorLattice

/-! ### Section 1: Vector Lattice and Dedekind Completeness of `PopovMap E F` -/

section PopovLattice
variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]

omit [IsOrderedAddMonoid F] in
private lemma nonempty_frag_image (T : PopovMap E F) (x : E) :
    (T '' {y : E | IsFragment y x}).Nonempty := ⟨T 0, 0, isFragment_zero x, rfl⟩

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
private lemma bddAbove_frag_image (T : PopovMap E F) (x : E) :
    BddAbove (T '' {y : E | IsFragment y x}) :=
  (isOrderBoundedSet_iff_bddBelow_and_bddAbove.mp (T.isLaterallyOrderBounded x)).2

/-- Positive-part operator `T ⊔ 0` on `PopovMap E F`, defined by `x ↦ sSup (T '' F_x)`. -/
noncomputable def popovPosOp (T : PopovMap E F) : PopovMap E F where
  toFun x := sSup (T '' {y : E | IsFragment y x})
  map_add_of_disjoint' x₁ x₂ hdisj := by
    have hset : T '' {y : E | IsFragment y (x₁ + x₂)} =
        (T '' {y : E | IsFragment y x₁}) + (T '' {y : E | IsFragment y x₂}) := by
      ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_add]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨y₁, y₂, hy₁, hy₂, rfl⟩ := (isFragment_add_iff_of_disjoint hdisj).mp hy
        have hy₁₂ := disjoint_of_abs_le_left hy₁.abs_le (disjoint_of_abs_le_right hy₂.abs_le hdisj)
        exact ⟨T y₁, ⟨y₁, hy₁, rfl⟩, T y₂, ⟨y₂, hy₂, rfl⟩, (T.map_add_of_disjoint hy₁₂).symm⟩
      · rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
        have hy₁₂ := disjoint_of_abs_le_left hy₁.abs_le (disjoint_of_abs_le_right hy₂.abs_le hdisj)
        exact ⟨y₁ + y₂, (isFragment_add_iff_of_disjoint hdisj).mpr ⟨y₁, y₂, hy₁, hy₂, rfl⟩,
          T.map_add_of_disjoint hy₁₂⟩
    change sSup (T '' {y : E | IsFragment y (x₁ + x₂)}) =
      sSup (T '' {y : E | IsFragment y x₁}) + sSup (T '' {y : E | IsFragment y x₂})
    rw [hset]
    exact csSup_add (nonempty_frag_image T x₁) (bddAbove_frag_image T x₁)
      (nonempty_frag_image T x₂) (bddAbove_frag_image T x₂)
  isLaterallyOrderBounded' x := by
    obtain ⟨u, _, hu⟩ := isOrderBoundedSet_iff_exists_abs_le.mp (T.isLaterallyOrderBounded x)
    refine ⟨0, u, ?_⟩; rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, csSup_le (nonempty_frag_image T y) ?_⟩
    · simpa only [PopovMap.map_zero] using
        le_csSup (bddAbove_frag_image T y) ⟨0, isFragment_zero y, rfl⟩
    · rintro _ ⟨z, hzy, rfl⟩
      exact (le_abs_self (T z)).trans (hu (T z) ⟨z, hzy.trans hy, rfl⟩)

lemma popovPosOp_apply (T : PopovMap E F) (x : E) :
    popovPosOp T x = sSup (T '' {y : E | IsFragment y x}) := rfl

lemma zero_le_popovPosOp (T : PopovMap E F) : 0 ≤ popovPosOp T := fun x ↦ by
  simpa only [PopovMap.zero_apply, popovPosOp_apply, PopovMap.map_zero] using
    le_csSup (bddAbove_frag_image T x) ⟨0, isFragment_zero x, rfl⟩

lemma self_le_popovPosOp (T : PopovMap E F) : T ≤ popovPosOp T := fun x ↦
  le_csSup (bddAbove_frag_image T x) ⟨x, isFragment_self x, rfl⟩

lemma popovPosOp_le (T U : PopovMap E F) (hTU : T ≤ U) (h0U : 0 ≤ U) :
    popovPosOp T ≤ U := fun x ↦
  csSup_le (nonempty_frag_image T x) <| by
    rintro _ ⟨y, hy, rfl⟩
    have hUx : U x = U y + U (x - y) := by
      conv_lhs => rw [← add_sub_cancel y x]
      exact U.map_add_of_disjoint ((isFragment_iff y x).mp hy)
    exact (hTU y).trans ((le_add_of_nonneg_right (h0U (x - y))).trans_eq hUx.symm)

/-- Binary supremum operation `S ⊔ T := S + (T - S)⁺` on `PopovMap E F`. -/
noncomputable def popovSup (S T : PopovMap E F) : PopovMap E F := S + popovPosOp (T - S)

lemma popovSup_def (S T : PopovMap E F) : popovSup S T = S + popovPosOp (T - S) := rfl

/-- Binary infimum operation `S ⊓ T := -((-S) ⊔ (-T))` on `PopovMap E F`. -/
noncomputable def popovInf (S T : PopovMap E F) : PopovMap E F := -(-S + popovPosOp (-T - -S))

lemma popovInf_def (S T : PopovMap E F) : popovInf S T = -(-S + popovPosOp (-T - -S)) := rfl

/-- **Pliev–Ramdane lattice structure** on `PopovMap E F` when `F` is Dedekind complete. -/
@[instance_reducible]
noncomputable def popovLattice : Lattice (PopovMap E F) where
  toPartialOrder := PopovMap.popovPartialOrder
  sup := popovSup
  le_sup_left S T := by
    simpa only [popovSup_def, add_zero] using add_le_add_right (zero_le_popovPosOp (T - S)) S
  le_sup_right S T := (add_sub_cancel S T).symm.le.trans
    (add_le_add_right (self_le_popovPosOp (T - S)) S)
  sup_le S T U hSU hTU := le_sub_iff_add_le'.mp <|
    popovPosOp_le (T - S) (U - S) (sub_le_sub_right hTU S) (sub_nonneg.mpr hSU)
  inf := popovInf
  inf_le_left S T := neg_le.mpr <| by
    simpa only [add_zero] using add_le_add_right (zero_le_popovPosOp (-T - -S)) (-S)
  inf_le_right S T := neg_le.mpr <| (add_sub_cancel (-S) (-T)).symm.le.trans
    (add_le_add_right (self_le_popovPosOp (-T - -S)) (-S))
  le_inf U S T hUS hUT := le_neg.mpr <| le_sub_iff_add_le'.mp <|
    popovPosOp_le (-T - -S) (-U - -S)
      (sub_le_sub_right (neg_le_neg hUT) (-S)) (sub_nonneg.mpr (neg_le_neg hUS))

/-- Canonical `Lattice` instance on `PopovMap E F` when `F` is Dedekind complete. -/
noncomputable instance PopovMap.instLattice : Lattice (PopovMap E F) := popovLattice

/-- Least-upper-bound characterization of `T⁺ x` over `T '' {y | IsFragment y x}`. -/
theorem PopovMap.isLUB_posPart_apply (T : PopovMap E F) (x : E) :
    IsLUB (T '' {y : E | IsFragment y x}) (T⁺ x) := by
  have heq : T⁺ = popovPosOp T :=
    le_antisymm (sup_le (self_le_popovPosOp T) (zero_le_popovPosOp T))
      (popovPosOp_le T T⁺ (le_posPart T) (posPart_nonneg T))
  rw [heq, popovPosOp_apply]
  exact isLUB_csSup (nonempty_frag_image T x) (bddAbove_frag_image T x)

/-- **Popov positive-part formula**: `T⁺ x = sSup (T '' {y : E | IsFragment y x})`. -/
@[simp, grind =]
theorem PopovMap.posPart_apply (T : PopovMap E F) (x : E) :
    T⁺ x = sSup (T '' {y : E | IsFragment y x}) :=
  ((PopovMap.isLUB_posPart_apply T x).csSup_eq (nonempty_frag_image T x)).symm

/-- Least-upper-bound characterization of `T⁻ x` over `(fun y ↦ -T y) '' {y | IsFragment y x}`. -/
theorem PopovMap.isLUB_negPart_apply (T : PopovMap E F) (x : E) :
    IsLUB ((fun y : E ↦ -T y) '' {y : E | IsFragment y x}) (T⁻ x) := by
  rw [← posPart_neg]; exact PopovMap.isLUB_posPart_apply (-T) x

/-- Greatest-lower-bound characterization of `-T⁻ x` over `T '' {y : E | IsFragment y x}`. -/
theorem PopovMap.isGLB_neg_negPart_apply (T : PopovMap E F) (x : E) :
    IsGLB (T '' {y : E | IsFragment y x}) (-T⁻ x) := by
  have hL := PopovMap.isLUB_negPart_apply T x
  have himg : (fun y : E ↦ -T y) '' {y : E | IsFragment y x} =
      -(T '' {y : E | IsFragment y x}) := by
    ext w; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, (neg_neg (T y)).symm⟩,
      by rintro ⟨y, hy, hw⟩; exact ⟨y, hy, neg_eq_iff_eq_neg.mpr hw⟩⟩
  rw [himg] at hL; exact isLUB_neg_iff_isGLB.mp (by simpa using hL)

/-- **Popov negative-part formula**: `T⁻ x = -sInf (T '' {y : E | IsFragment y x})`. -/
@[simp, grind =]
theorem PopovMap.negPart_apply (T : PopovMap E F) (x : E) :
    T⁻ x = -sInf (T '' {y : E | IsFragment y x}) :=
  neg_eq_iff_eq_neg.mp
    ((PopovMap.isGLB_neg_negPart_apply T x).csInf_eq (nonempty_frag_image T x)).symm

/-- Alternative supremum formula for `T⁻ x`: `T⁻ x = sSup ((fun y ↦ -T y) '' F_x)`. -/
theorem PopovMap.negPart_apply_eq_sSup_neg (T : PopovMap E F) (x : E) :
    T⁻ x = sSup ((fun y : E ↦ -T y) '' {y : E | IsFragment y x}) := by
  rw [← posPart_neg, PopovMap.posPart_apply (-T) x]; rfl

/-- Pointwise decomposition `|T| x = T⁺ x + T⁻ x` for every `x : E`. -/
theorem PopovMap.abs_apply_eq_add (T : PopovMap E F) (x : E) : |T| x = T⁺ x + T⁻ x := by
  rw [← posPart_add_negPart T, PopovMap.add_apply]

/-- **Popov modulus formula**:
`|T| x = sSup (T '' {y : E | IsFragment y x}) - sInf (T '' {y : E | IsFragment y x})`. -/
@[simp, grind =]
theorem PopovMap.abs_apply (T : PopovMap E F) (x : E) :
    |T| x = sSup (T '' {y : E | IsFragment y x}) - sInf (T '' {y : E | IsFragment y x}) := by
  rw [PopovMap.abs_apply_eq_add, PopovMap.posPart_apply, PopovMap.negPart_apply, sub_eq_add_neg]

/-- **Modulus domination**: `|T x| ≤ |T| x` for every `T : PopovMap E F` and `x : E`. -/
theorem PopovMap.abs_apply_le_abs (T : PopovMap E F) (x : E) : |T x| ≤ |T| x := by
  rw [PopovMap.abs_apply_eq_add]
  have hneg0 : 0 ≤ T⁻ x := (posPart_nonneg (-T) : 0 ≤ (-T)⁺) x
  have hpos0 : 0 ≤ T⁺ x := (posPart_nonneg T : 0 ≤ T⁺) x
  exact sup_le (((PopovMap.isLUB_posPart_apply T x).1 ⟨x, isFragment_self x, rfl⟩).trans
      (le_add_of_nonneg_right hneg0))
    (((PopovMap.isLUB_negPart_apply T x).1 ⟨x, isFragment_self x, rfl⟩).trans
      (le_add_of_nonneg_left hpos0))

/-- Least-upper-bound characterization of `(T ⊔ S) x` over fragment decompositions of `x`. -/
theorem PopovMap.isLUB_sup_apply (T S : PopovMap E F) (x : E) :
    IsLUB {z : F | ∃ y : E, IsFragment y x ∧ z = T y + S (x - y)} ((T ⊔ S) x) := by
  have heq : (T ⊔ S) x = S x + (T - S)⁺ x := by rw [sup_eq_add_posPart_sub, PopovMap.add_apply]
  have hset : {z : F | ∃ y : E, IsFragment y x ∧ z = T y + S (x - y)} =
      (OrderIso.addLeft (S x)) '' ((T - S) '' {y : E | IsFragment y x}) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, OrderIso.addLeft_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩; refine ⟨(T - S) y, ⟨y, hy, rfl⟩, ?_⟩
      rw [PopovMap.sub_apply, S.isOrthogonallyAdditive.map_sub_of_isFragment hy]; abel
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; refine ⟨y, hy, ?_⟩
      rw [PopovMap.sub_apply, S.isOrthogonallyAdditive.map_sub_of_isFragment hy]; abel
  rw [heq, hset]
  exact (OrderIso.addLeft (S x)).isLUB_image'.mpr (PopovMap.isLUB_posPart_apply (T - S) x)

/-- **Popov binary-join formula**:
`(T ⊔ S) x = sSup {z : F | ∃ y : E, IsFragment y x ∧ z = T y + S (x - y)}`. -/
@[simp, grind =]
theorem PopovMap.sup_apply (T S : PopovMap E F) (x : E) :
    (T ⊔ S) x = sSup {z : F | ∃ y : E, IsFragment y x ∧ z = T y + S (x - y)} :=
  ((PopovMap.isLUB_sup_apply T S x).csSup_eq ⟨T 0 + S (x - 0), 0, isFragment_zero x, rfl⟩).symm

/-- Greatest-lower-bound characterization of `(T ⊓ S) x` over fragment decompositions of `x`. -/
theorem PopovMap.isGLB_inf_apply (T S : PopovMap E F) (x : E) :
    IsGLB {z : F | ∃ y : E, IsFragment y x ∧ z = T y + S (x - y)} ((T ⊓ S) x) := by
  have hinf : (T ⊓ S) x = -((-T ⊔ -S) x) := by
    rw [show T ⊓ S = -(-T ⊔ -S) by rw [neg_sup, neg_neg, neg_neg], PopovMap.neg_apply]
  have hL := PopovMap.isLUB_sup_apply (-T) (-S) x
  refine ⟨fun _ ⟨y, hy, hz⟩ ↦ ?_, fun c hc ↦ ?_⟩
  · subst hz; rw [hinf, neg_le]; exact hL.1 ⟨y, hy, by simp only [PopovMap.neg_apply]; abel⟩
  · rw [hinf, le_neg]; refine hL.2 ?_; rintro _ ⟨y, hy, rfl⟩
    exact (show (-T) y + (-S) (x - y) = -(T y + S (x - y)) by
        simp only [PopovMap.neg_apply]; abel) ▸
      neg_le_neg (hc ⟨y, hy, rfl⟩)

/-- **Popov binary-meet formula**:
`(T ⊓ S) x = sInf {z : F | ∃ y : E, IsFragment y x ∧ z = T y + S (x - y)}`. -/
@[simp, grind =]
theorem PopovMap.inf_apply (T S : PopovMap E F) (x : E) :
    (T ⊓ S) x = sInf {z : F | ∃ y : E, IsFragment y x ∧ z = T y + S (x - y)} :=
  ((PopovMap.isGLB_inf_apply T S x).csInf_eq ⟨T 0 + S (x - 0), 0, isFragment_zero x, rfl⟩).symm

/-! #### Dedekind Completeness of `PopovMap E F` -/

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
private lemma bddAbove_eval_of_bddAbove {𝒜 : Set (PopovMap E F)} (h𝒜 : BddAbove 𝒜) (x : E) :
    BddAbove ((fun T : PopovMap E F ↦ T x) '' 𝒜) :=
  let ⟨U, hU⟩ := h𝒜; ⟨U x, by rintro _ ⟨T, hT, rfl⟩; exact hU hT x⟩

omit [IsOrderedAddMonoid E] in
private lemma exists_lub_of_directed {𝒜 : Set (PopovMap E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) (hdir : DirectedOn (· ≤ ·) 𝒜) :
    ∃ S : PopovMap E F, IsLUB 𝒜 S ∧
      ∀ x : E, IsLUB ((fun T : PopovMap E F ↦ T x) '' 𝒜) (S x) := by
  obtain ⟨T₀, hT₀⟩ := hne; obtain ⟨U, hU⟩ := hbdd
  have hne' : 𝒜.Nonempty := ⟨T₀, hT₀⟩
  let σ : E → F := fun x ↦ sSup ((fun T : PopovMap E F ↦ T x) '' 𝒜)
  have hσ : ∀ x : E, IsLUB ((fun T : PopovMap E F ↦ T x) '' 𝒜) (σ x) := fun x ↦
    isLUB_csSup (hne'.image _) (bddAbove_eval_of_bddAbove ⟨U, hU⟩ x)
  have hσ_oao : IsOrthogonallyAdditive σ := fun x₁ x₂ hdisj ↦ le_antisymm
    ((hσ (x₁ + x₂)).2 <| by
      rintro _ ⟨T, hT, rfl⟩; dsimp only; rw [T.map_add_of_disjoint hdisj]
      exact add_le_add ((hσ x₁).1 ⟨T, hT, rfl⟩) ((hσ x₂).1 ⟨T, hT, rfl⟩))
    (by
      rw [← le_sub_iff_add_le']; refine (hσ x₂).2 ?_; rintro _ ⟨T₂, hT₂, rfl⟩
      rw [le_sub_iff_add_le', ← le_sub_iff_add_le]; refine (hσ x₁).2 ?_; rintro _ ⟨T₁, hT₁, rfl⟩
      obtain ⟨T₃, hT₃, h13, h23⟩ := hdir T₁ hT₁ T₂ hT₂
      exact le_sub_iff_add_le'.mpr <| (add_comm (T₂ x₂) (T₁ x₁)).trans_le <|
        (add_le_add (h13 x₁) (h23 x₂)).trans <|
          (T₃.map_add_of_disjoint hdisj).symm.trans_le ((hσ (x₁ + x₂)).1 ⟨T₃, hT₃, rfl⟩))
  have hσ_lat : IsLaterallyOrderBounded σ := fun x ↦ by
    obtain ⟨a₀, _, h₀⟩ := T₀.isLaterallyOrderBounded x
    obtain ⟨_, b₁, h₁⟩ := U.isLaterallyOrderBounded x
    refine ⟨a₀, b₁, ?_⟩; rintro _ ⟨y, hy, rfl⟩
    exact ⟨(h₀ ⟨y, hy, rfl⟩).1.trans ((hσ y).1 ⟨T₀, hT₀, rfl⟩),
      ((hσ y).2 (by rintro _ ⟨T, hT, rfl⟩; exact hU hT y)).trans (h₁ ⟨y, hy, rfl⟩).2⟩
  exact ⟨⟨σ, hσ_oao, hσ_lat⟩, ⟨fun T hT x ↦ (hσ x).1 ⟨T, hT, rfl⟩,
    fun W hW x ↦ (hσ x).2 (by rintro _ ⟨T, hT, rfl⟩; exact hW hT x)⟩, hσ⟩

lemma exists_isLUB_popov_of_bddAbove {𝒜 : Set (PopovMap E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) : ∃ S : PopovMap E F, IsLUB 𝒜 S := by
  classical
  let 𝒜fin : Set (PopovMap E F) := {S | ∃ (s : Finset (PopovMap E F)) (hs : s.Nonempty),
    (↑s : Set (PopovMap E F)) ⊆ 𝒜 ∧ S = s.sup' hs id}
  obtain ⟨T₀, hT₀⟩ := hne; obtain ⟨U, hU⟩ := hbdd
  have hne_f : 𝒜fin.Nonempty :=
    ⟨T₀, {T₀}, Finset.singleton_nonempty T₀, by simp [hT₀], (Finset.sup'_singleton id).symm⟩
  have hbdd_f : BddAbove 𝒜fin :=
    ⟨U, by rintro _ ⟨s, hs, hs𝒜, rfl⟩; exact Finset.sup'_le hs id fun T hT ↦ hU (hs𝒜 hT)⟩
  have hdir_f : DirectedOn (· ≤ ·) 𝒜fin := by
    rintro _ ⟨s₁, hs₁, h1, rfl⟩ _ ⟨s₂, hs₂, h2, rfl⟩
    exact ⟨(s₁ ∪ s₂).sup' (hs₁.mono Finset.subset_union_left) id,
      ⟨s₁ ∪ s₂, hs₁.mono Finset.subset_union_left,
        by rw [Finset.coe_union]; exact Set.union_subset h1 h2, rfl⟩,
      Finset.sup'_mono id Finset.subset_union_left hs₁,
      Finset.sup'_mono id Finset.subset_union_right hs₂⟩
  obtain ⟨S, hS, _⟩ := exists_lub_of_directed hne_f hbdd_f hdir_f
  exact ⟨S, ⟨fun T hT ↦ hS.1 ⟨{T}, Finset.singleton_nonempty T, by simp [hT],
      (Finset.sup'_singleton id).symm⟩,
    fun W hW ↦ hS.2 <| by
      rintro _ ⟨s, hs, hs𝒜, rfl⟩; exact Finset.sup'_le hs id fun T hT ↦ hW (hs𝒜 hT)⟩⟩

/-- Explicit `SupSet` witness on `PopovMap E F`. -/
@[instance_reducible]
noncomputable def popovSupSet : SupSet (PopovMap E F) :=
  ⟨fun 𝒜 ↦ @dite _ (𝒜.Nonempty ∧ BddAbove 𝒜) (Classical.propDecidable _)
    (fun h ↦ (exists_isLUB_popov_of_bddAbove h.1 h.2).choose) (fun _ ↦ 0)⟩

/-- Canonical `SupSet` instance on `PopovMap E F`. -/
noncomputable instance PopovMap.instSupSet : SupSet (PopovMap E F) := popovSupSet

/-- Explicit `InfSet` witness on `PopovMap E F` dualizing `sSup` via `-sSup (-𝒜)`. -/
@[instance_reducible]
noncomputable def popovInfSet : InfSet (PopovMap E F) := ⟨fun 𝒜 ↦ -sSup (-𝒜)⟩

/-- Canonical `InfSet` instance on `PopovMap E F`. -/
noncomputable instance PopovMap.instInfSet : InfSet (PopovMap E F) := popovInfSet

lemma isLUB_popovSupSet {𝒜 : Set (PopovMap E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) : IsLUB 𝒜 (sSup 𝒜) := by
  have h : sSup 𝒜 = (exists_isLUB_popov_of_bddAbove hne hbdd).choose :=
    dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)
  rw [h]; exact (exists_isLUB_popov_of_bddAbove hne hbdd).choose_spec

/-- **Pliev–Ramdane Dedekind completeness theorem**: `PopovMap E F` is Dedekind complete whenever
`F` is Dedekind complete. -/
@[instance_reducible]
noncomputable def popovConditionallyCompleteLattice :
    ConditionallyCompleteLattice (PopovMap E F) where
  toLattice := popovLattice
  toSupSet := popovSupSet
  toInfSet := popovInfSet
  isLUB_csSup _ hne hbdd := isLUB_popovSupSet hne hbdd
  isGLB_csInf 𝒜 hne := fun ⟨L, hL⟩ ↦
    let hLUB := isLUB_popovSupSet hne.neg ⟨-L, fun _ hT ↦ by
      rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hL hT)⟩
    ⟨fun _ hT ↦ neg_le.mp (hLUB.1 (Set.neg_mem_neg.mpr hT)), fun _ hW ↦ le_neg.mpr <|
      hLUB.2 fun _ hT ↦ by rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hW hT)⟩

/-- Canonical `ConditionallyCompleteLattice` instance on `PopovMap E F`. -/
noncomputable instance PopovMap.instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (PopovMap E F) := popovConditionallyCompleteLattice

/-- **Upward-directed supremum evaluation on `PopovMap E F`**: when `𝒜` is nonempty, bounded above,
and directed upward, `(sSup 𝒜) x = sSup ((fun T ↦ T x) '' 𝒜)` at every `x : E`. -/
theorem PopovMap.csSup_apply_of_directed {𝒜 : Set (PopovMap E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) (hdir : DirectedOn (· ≤ ·) 𝒜) (x : E) :
    (sSup 𝒜) x = sSup ((fun T : PopovMap E F ↦ T x) '' 𝒜) := by
  obtain ⟨S, hS_lub, hS_eval⟩ := exists_lub_of_directed hne hbdd hdir
  rw [(isLUB_popovSupSet hne hbdd).unique hS_lub]
  exact ((hS_eval x).csSup_eq (hne.image _)).symm

end PopovLattice

/-! ### Section 2: Vector Lattice and Dedekind Completeness of `UrysonMap E F` -/

section UrysonLattice
variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]

lemma isOrderBounded_popovPosOp (T : UrysonMap E F) :
    IsOrderBounded (popovPosOp (UrysonMap.toPopov T) : E → F) := by
  refine isOrderBounded_iff_Icc_neg_self.mpr fun e _ ↦ ?_
  obtain ⟨u, _, hu⟩ :=
    isOrderBoundedSet_iff_exists_abs_le.mp (T.isOrderBounded (isOrderBoundedSet_Icc (-e) e))
  refine ⟨0, u, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  refine ⟨zero_le_popovPosOp (UrysonMap.toPopov T) x, ?_⟩
  rw [popovPosOp_apply]
  refine csSup_le ⟨UrysonMap.toPopov T 0, 0, isFragment_zero x, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy_abs : |y| ≤ e := hy.abs_le.trans (abs_le'.mpr ⟨hx.2, neg_le.mp hx.1⟩)
  exact (le_abs_self (T y)).trans
    (hu (T y) ⟨y, ⟨neg_le.mp (abs_le'.mp hy_abs).2, (abs_le'.mp hy_abs).1⟩, rfl⟩)

/-- Positive-part operator `T ⊔ 0` on `UrysonMap E F`. -/
noncomputable def urysonPosOp (T : UrysonMap E F) : UrysonMap E F where
  toFun := popovPosOp (UrysonMap.toPopov T)
  map_add_of_disjoint' := (popovPosOp (UrysonMap.toPopov T)).isOrthogonallyAdditive
  isOrderBounded' := isOrderBounded_popovPosOp T

lemma zero_le_urysonPosOp (T : UrysonMap E F) : 0 ≤ urysonPosOp T :=
  zero_le_popovPosOp (UrysonMap.toPopov T)

lemma self_le_urysonPosOp (T : UrysonMap E F) : T ≤ urysonPosOp T :=
  self_le_popovPosOp (UrysonMap.toPopov T)

lemma urysonPosOp_le (T U : UrysonMap E F) (hTU : T ≤ U) (h0U : 0 ≤ U) :
    urysonPosOp T ≤ U :=
  popovPosOp_le (UrysonMap.toPopov T) (UrysonMap.toPopov U) hTU h0U

/-- Binary supremum operation `S ⊔ T := S + (T - S)⁺` on `UrysonMap E F`. -/
noncomputable def urysonSup (S T : UrysonMap E F) : UrysonMap E F := S + urysonPosOp (T - S)

lemma urysonSup_def (S T : UrysonMap E F) : urysonSup S T = S + urysonPosOp (T - S) := rfl

/-- Binary infimum operation `S ⊓ T := -((-S) ⊔ (-T))` on `UrysonMap E F`. -/
noncomputable def urysonInf (S T : UrysonMap E F) : UrysonMap E F := -(-S + urysonPosOp (-T - -S))

lemma urysonInf_def (S T : UrysonMap E F) : urysonInf S T = -(-S + urysonPosOp (-T - -S)) := rfl

/-- **Mazón–Segura lattice structure** on `UrysonMap E F` when `F` is Dedekind complete. -/
@[instance_reducible]
noncomputable def urysonLattice : Lattice (UrysonMap E F) where
  toPartialOrder := UrysonMap.urysonPartialOrder
  sup := urysonSup
  le_sup_left S T := by
    simpa only [urysonSup_def, add_zero] using add_le_add_right (zero_le_urysonPosOp (T - S)) S
  le_sup_right S T := (add_sub_cancel S T).symm.le.trans
    (add_le_add_right (self_le_urysonPosOp (T - S)) S)
  sup_le S T U hSU hTU := le_sub_iff_add_le'.mp <|
    urysonPosOp_le (T - S) (U - S) (sub_le_sub_right hTU S) (sub_nonneg.mpr hSU)
  inf := urysonInf
  inf_le_left S T := neg_le.mpr <| by
    simpa only [add_zero] using add_le_add_right (zero_le_urysonPosOp (-T - -S)) (-S)
  inf_le_right S T := neg_le.mpr <| (add_sub_cancel (-S) (-T)).symm.le.trans
    (add_le_add_right (self_le_urysonPosOp (-T - -S)) (-S))
  le_inf U S T hUS hUT := le_neg.mpr <| le_sub_iff_add_le'.mp <|
    urysonPosOp_le (-T - -S) (-U - -S)
      (sub_le_sub_right (neg_le_neg hUT) (-S)) (sub_nonneg.mpr (neg_le_neg hUS))

/-- Canonical `Lattice` instance on `UrysonMap E F` when `F` is Dedekind complete. -/
noncomputable instance UrysonMap.instLattice : Lattice (UrysonMap E F) := urysonLattice

/-- `UrysonMap.toPopov` preserves binary suprema `⊔`. -/
@[simp, grind =]
theorem UrysonMap.toPopov_sup (S T : UrysonMap E F) :
    UrysonMap.toPopov (S ⊔ T) = UrysonMap.toPopov S ⊔ UrysonMap.toPopov T := rfl

/-- `UrysonMap.toPopov` preserves binary infima `⊓`. -/
@[simp, grind =]
theorem UrysonMap.toPopov_inf (S T : UrysonMap E F) :
    UrysonMap.toPopov (S ⊓ T) = UrysonMap.toPopov S ⊓ UrysonMap.toPopov T := rfl

/-- `UrysonMap.toPopov` preserves positive parts `T⁺`. -/
@[simp, grind =]
theorem UrysonMap.toPopov_posPart (T : UrysonMap E F) :
    UrysonMap.toPopov T⁺ = (UrysonMap.toPopov T)⁺ := rfl

/-- `UrysonMap.toPopov` preserves negative parts `T⁻`. -/
@[simp, grind =]
theorem UrysonMap.toPopov_negPart (T : UrysonMap E F) :
    UrysonMap.toPopov T⁻ = (UrysonMap.toPopov T)⁻ := rfl

/-- `UrysonMap.toPopov` preserves moduli `|T|`. -/
@[simp, grind =]
theorem UrysonMap.toPopov_abs (T : UrysonMap E F) :
    UrysonMap.toPopov |T| = |UrysonMap.toPopov T| := rfl

section ModuleTransfer
variable [Module ℝ F] [PosSMulMono ℝ F]

/-- `UrysonMap.toPopovMap` preserves binary suprema `⊔`. -/
@[simp, grind =]
theorem UrysonMap.toPopovMap_sup (S T : UrysonMap E F) :
    UrysonMap.toPopovMap (S ⊔ T) = UrysonMap.toPopovMap S ⊔ UrysonMap.toPopovMap T := rfl

/-- `UrysonMap.toPopovMap` preserves binary infima `⊓`. -/
@[simp, grind =]
theorem UrysonMap.toPopovMap_inf (S T : UrysonMap E F) :
    UrysonMap.toPopovMap (S ⊓ T) = UrysonMap.toPopovMap S ⊓ UrysonMap.toPopovMap T := rfl

/-- `UrysonMap.toPopovMap` preserves positive parts `T⁺`. -/
@[simp, grind =]
theorem UrysonMap.toPopovMap_posPart (T : UrysonMap E F) :
    UrysonMap.toPopovMap T⁺ = (UrysonMap.toPopovMap T)⁺ := rfl

/-- `UrysonMap.toPopovMap` preserves negative parts `T⁻`. -/
@[simp, grind =]
theorem UrysonMap.toPopovMap_negPart (T : UrysonMap E F) :
    UrysonMap.toPopovMap T⁻ = (UrysonMap.toPopovMap T)⁻ := rfl

/-- `UrysonMap.toPopovMap` preserves moduli `|T|`. -/
@[simp, grind =]
theorem UrysonMap.toPopovMap_abs (T : UrysonMap E F) :
    UrysonMap.toPopovMap |T| = |UrysonMap.toPopovMap T| := rfl

end ModuleTransfer

/-- **Mazón–Segura binary-join formula** on `UrysonMap E F`. -/
@[simp, grind =]
theorem UrysonMap.sup_apply (T S : UrysonMap E F) (x : E) :
    (T ⊔ S) x = sSup {z : F | ∃ y : E, IsFragment y x ∧ z = T y + S (x - y)} := by
  rw [← UrysonMap.toPopov_apply, UrysonMap.toPopov_sup, PopovMap.sup_apply]; rfl

/-- **Mazón–Segura binary-meet formula** on `UrysonMap E F`. -/
@[simp, grind =]
theorem UrysonMap.inf_apply (T S : UrysonMap E F) (x : E) :
    (T ⊓ S) x = sInf {z : F | ∃ y : E, IsFragment y x ∧ z = T y + S (x - y)} := by
  rw [← UrysonMap.toPopov_apply, UrysonMap.toPopov_inf, PopovMap.inf_apply]; rfl

/-- **Mazón–Segura positive-part formula** on `UrysonMap E F`. -/
@[simp, grind =]
theorem UrysonMap.posPart_apply (T : UrysonMap E F) (x : E) :
    T⁺ x = sSup (T '' {y : E | IsFragment y x}) := by
  rw [← UrysonMap.toPopov_apply, UrysonMap.toPopov_posPart, PopovMap.posPart_apply]; rfl

/-- **Mazón–Segura negative-part formula** on `UrysonMap E F`. -/
@[simp, grind =]
theorem UrysonMap.negPart_apply (T : UrysonMap E F) (x : E) :
    T⁻ x = -sInf (T '' {y : E | IsFragment y x}) := by
  rw [← UrysonMap.toPopov_apply, UrysonMap.toPopov_negPart, PopovMap.negPart_apply]; rfl

/-- Pointwise decomposition `|T| x = T⁺ x + T⁻ x` on `UrysonMap E F`. -/
theorem UrysonMap.abs_apply_eq_add (T : UrysonMap E F) (x : E) : |T| x = T⁺ x + T⁻ x := by
  rw [← posPart_add_negPart T, UrysonMap.add_apply]

/-- **Mazón–Segura modulus formula** on `UrysonMap E F`. -/
@[simp, grind =]
theorem UrysonMap.abs_apply (T : UrysonMap E F) (x : E) :
    |T| x = sSup (T '' {y : E | IsFragment y x}) - sInf (T '' {y : E | IsFragment y x}) := by
  rw [← UrysonMap.toPopov_apply, UrysonMap.toPopov_abs, PopovMap.abs_apply]; rfl

/-- **Modulus domination** on `UrysonMap E F`: `|T x| ≤ |T| x`. -/
theorem UrysonMap.abs_apply_le_abs (T : UrysonMap E F) (x : E) : |T x| ≤ |T| x := by
  rw [← UrysonMap.toPopov_apply |T|, UrysonMap.toPopov_abs]
  exact PopovMap.abs_apply_le_abs (UrysonMap.toPopov T) x

/-- **Order-ideal solidness of `UrysonMap` inside `PopovMap`**: if `S : PopovMap E F` satisfies
`|S| ≤ |UrysonMap.toPopov T|` in `PopovMap E F` for `T : UrysonMap E F`, then `S` is order
bounded. -/
theorem isOrderBounded_of_abs_le_uryson
    {S : PopovMap E F} {T : UrysonMap E F} (hle : |S| ≤ |UrysonMap.toPopov T|) :
    IsOrderBounded (S : E → F) := by
  refine isOrderBounded_iff_Icc_neg_self.mpr fun e _ ↦ ?_
  let modT : UrysonMap E F := |T|
  obtain ⟨u, hu0, hu⟩ :=
    isOrderBoundedSet_iff_exists_abs_le.mp (modT.isOrderBounded (isOrderBoundedSet_Icc (-e) e))
  refine isOrderBoundedSet_iff_exists_abs_le.mpr ⟨u, hu0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc |S x| ≤ |S| x := S.abs_apply_le_abs x
    _ ≤ |UrysonMap.toPopov T| x := hle x
    _ = modT x := by rw [← UrysonMap.toPopov_abs, UrysonMap.toPopov_apply]
    _ ≤ |modT x| := le_abs_self (modT x)
    _ ≤ u := hu (modT x) ⟨x, hx, rfl⟩

/-! #### Dedekind Completeness of `UrysonMap E F` -/

lemma exists_isLUB_uryson_of_bddAbove {𝒜 : Set (UrysonMap E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) : ∃ S : UrysonMap E F, IsLUB 𝒜 S := by
  obtain ⟨T₀, hT₀⟩ := hne; obtain ⟨U, hU⟩ := hbdd
  let 𝒜P : Set (PopovMap E F) := UrysonMap.toPopov '' 𝒜
  have hneP : 𝒜P.Nonempty := ⟨UrysonMap.toPopov T₀, T₀, hT₀, rfl⟩
  have hbddP : BddAbove 𝒜P := ⟨UrysonMap.toPopov U, by rintro _ ⟨T, hT, rfl⟩; exact hU hT⟩
  let SP : PopovMap E F := sSup 𝒜P
  have hLUB_P : IsLUB 𝒜P SP := isLUB_popovSupSet hneP hbddP
  have hT₀_le : UrysonMap.toPopov T₀ ≤ SP := hLUB_P.1 ⟨T₀, hT₀, rfl⟩
  have hSP_le : SP ≤ UrysonMap.toPopov U := hLUB_P.2 (by rintro _ ⟨T, hT, rfl⟩; exact hU hT)
  have hSP_ob : IsOrderBounded (SP : E → F) := by
    refine isOrderBounded_iff_Icc_neg_self.mpr fun e _ ↦ ?_
    obtain ⟨a₀, _, h₀⟩ := T₀.isOrderBounded (isOrderBoundedSet_Icc (-e) e)
    obtain ⟨_, b₁, h₁⟩ := U.isOrderBounded (isOrderBoundedSet_Icc (-e) e)
    refine ⟨a₀, b₁, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    exact ⟨(h₀ ⟨x, hx, rfl⟩).1.trans (hT₀_le x), (hSP_le x).trans (h₁ ⟨x, hx, rfl⟩).2⟩
  refine ⟨⟨SP, SP.isOrthogonallyAdditive, hSP_ob⟩, ⟨fun T hT x ↦ hLUB_P.1 ⟨T, hT, rfl⟩ x,
    fun W hW x ↦ @hLUB_P.2 (UrysonMap.toPopov W) (by rintro _ ⟨T, hT, rfl⟩; exact hW hT) x⟩⟩

/-- Explicit `SupSet` witness on `UrysonMap E F`. -/
@[instance_reducible]
noncomputable def urysonSupSet : SupSet (UrysonMap E F) :=
  ⟨fun 𝒜 ↦ @dite _ (𝒜.Nonempty ∧ BddAbove 𝒜) (Classical.propDecidable _)
    (fun h ↦ (exists_isLUB_uryson_of_bddAbove h.1 h.2).choose) (fun _ ↦ 0)⟩

/-- Canonical `SupSet` instance on `UrysonMap E F`. -/
noncomputable instance UrysonMap.instSupSet : SupSet (UrysonMap E F) := urysonSupSet

/-- Explicit `InfSet` witness on `UrysonMap E F` dualizing `sSup` via `-sSup (-𝒜)`. -/
@[instance_reducible]
noncomputable def urysonInfSet : InfSet (UrysonMap E F) := ⟨fun 𝒜 ↦ -sSup (-𝒜)⟩

/-- Canonical `InfSet` instance on `UrysonMap E F`. -/
noncomputable instance UrysonMap.instInfSet : InfSet (UrysonMap E F) := urysonInfSet

lemma isLUB_urysonSupSet {𝒜 : Set (UrysonMap E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) : IsLUB 𝒜 (sSup 𝒜) := by
  have h : sSup 𝒜 = (exists_isLUB_uryson_of_bddAbove hne hbdd).choose :=
    dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)
  rw [h]; exact (exists_isLUB_uryson_of_bddAbove hne hbdd).choose_spec

/-- **Mazón–Segura Dedekind completeness theorem**: `UrysonMap E F` is Dedekind complete whenever
`F` is Dedekind complete. -/
@[instance_reducible]
noncomputable def urysonConditionallyCompleteLattice :
    ConditionallyCompleteLattice (UrysonMap E F) where
  toLattice := urysonLattice
  toSupSet := urysonSupSet
  toInfSet := urysonInfSet
  isLUB_csSup _ hne hbdd := isLUB_urysonSupSet hne hbdd
  isGLB_csInf 𝒜 hne := fun ⟨L, hL⟩ ↦
    let hLUB := isLUB_urysonSupSet hne.neg ⟨-L, fun _ hT ↦ by
      rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hL hT)⟩
    ⟨fun _ hT ↦ neg_le.mp (hLUB.1 (Set.neg_mem_neg.mpr hT)), fun _ hW ↦ le_neg.mpr <|
      hLUB.2 fun _ hT ↦ by rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hW hT)⟩

/-- Canonical `ConditionallyCompleteLattice` instance on `UrysonMap E F`. -/
noncomputable instance UrysonMap.instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (UrysonMap E F) := urysonConditionallyCompleteLattice

end UrysonLattice

/-! ### Section 3: Order Continuity of Moduli of Popov Operators (Mykhaylyuk–Popov) -/

section OrderContinuousModulus

private structure StrictOrderBallIndex {E : Type*} [AddCommGroup E] [Lattice E]
    (S : Set E) (x : E) : Type _ where
  bound : E
  val : E
  bound_mem : bound ∈ S
  abs_sub_le : |val - x| ≤ bound

section BandProjectionInequality
variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]

omit [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F] in
private lemma bandProj_principalBand_eq_of_isFragment {w x' : E}
    (hB : IsProjectionBand (principalBand w)) (hw : IsFragment w x') :
    bandProj (principalBand w) hB x' = w := by
  have hw_disj : x' - w ∈ disjointComplement {w} := fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]; exact ((isFragment_iff w x').mp hw).symm
  have hle : principalBand w ≤ disjointComplementSubmodule (disjointComplement {w}) :=
    (principalBand_le_iff (isBand_disjointComplementSubmodule (disjointComplement {w}))).mpr
      (subset_disjointComplement_disjointComplement {w} (Set.mem_singleton w))
  exact bandProj_eq_of_decomp hB (mem_principalBand_self w)
    (fun b hb ↦ (hle hb (x' - w) hw_disj).symm) (add_sub_cancel w x').symm

private lemma exists_abs_sub_le_and_apply_sub_posPart_le (T : PopovMap E F) {x' x w : E}
    (hB : IsProjectionBand (principalBand w)) (hw : IsFragment w x') :
    ∃ u : E, |u - x| ≤ |x' - x| ∧ T w - (T⁺ : PopovMap E F) x ≤ T u - T x := by
  let B := principalBand w; let y := bandProj B hB x; let u := w + (x - y)
  have hTu : T u = T w + T (x - y) := T.map_add_of_disjoint
    (sub_bandProj_mem_disjointComplement B hB x w (mem_principalBand_self w)).symm
  have hTx : T x = T y + T (x - y) := by
    conv_lhs => rw [← add_sub_cancel y x]
    exact T.map_add_of_disjoint
      (sub_bandProj_mem_disjointComplement B hB x y (bandProj_mem B hB x)).symm
  have hTy_le : T y ≤ (T⁺ : PopovMap E F) x :=
    (PopovMap.isLUB_posPart_apply T x).1 ⟨y, isFragment_bandProj B hB x, rfl⟩
  have hu_sub : u - x = bandProj B hB (x' - x) := by
    rw [map_sub, bandProj_principalBand_eq_of_isFragment hB hw]; dsimp only [u, y]; abel
  exact ⟨u, hu_sub ▸ (isFragment_bandProj B hB (x' - x)).abs_le,
    (sub_le_sub_left hTy_le (T w)).trans_eq (by rw [hTu, hTx]; abel)⟩

private lemma exists_abs_sub_le_and_apply_sub_posPart_le_symm (T : PopovMap E F) {x' x y : E}
    (hB : IsProjectionBand (principalBand y)) (hy : IsFragment y x) :
    ∃ z : E, |z - x| ≤ |x' - x| ∧ T y - (T⁺ : PopovMap E F) x' ≤ T x - T z := by
  let B := principalBand y; let w := bandProj B hB x'; let z := x - y + w
  have hx_yw : Disjoint (x - y) w := by
    rw [show x - y = x - bandProj B hB x by rw [bandProj_principalBand_eq_of_isFragment hB hy]]
    exact sub_bandProj_mem_disjointComplement B hB x w (bandProj_mem B hB x')
  have hTz : T z = T (x - y) + T w := T.map_add_of_disjoint hx_yw
  have hTx : T x = T y + T (x - y) := by
    conv_lhs => rw [← add_sub_cancel y x]; exact T.map_add_of_disjoint ((isFragment_iff y x).mp hy)
  have hTw_le : T w ≤ (T⁺ : PopovMap E F) x' :=
    (PopovMap.isLUB_posPart_apply T x').1 ⟨w, isFragment_bandProj B hB x', rfl⟩
  have hz_sub : z - x = bandProj B hB (x' - x) := by
    rw [map_sub, bandProj_principalBand_eq_of_isFragment hB hy]; dsimp only [z, w]; abel
  exact ⟨z, hz_sub ▸ (isFragment_bandProj B hB (x' - x)).abs_le,
    (sub_le_sub_left hTw_le (T y)).trans_eq (by rw [hTx, hTz]; abel)⟩

/-- **Mykhaylyuk–Popov theorem**: if `E` is a real vector lattice with the principal projection
property and `F` is Dedekind complete, then for every order-continuous Popov operator
`T : PopovMap E F`, its positive part `T⁺ : PopovMap E F` is order continuous. -/
theorem PopovMap.isOrderContinuous_posPart (hppp : HasPrincipalProjectionProperty E)
    (T : PopovMap E F) (hoc : IsOrderContinuous (T : E → F)) :
    IsOrderContinuous ((T⁺ : PopovMap E F) : E → F) := by
  refine isOrderContinuous_iff.mpr fun Γ _ _ _ x' x hx' ↦ ?_
  obtain ⟨S, ⟨s₁, hs₁⟩, hdirS, hglbS, hboundS⟩ := orderTendsto_iff.mp hx'
  by_cases hmin : ∃ s₀ ∈ S, ∀ s ∈ S, s₀ ≤ s
  · obtain ⟨s₀, hs₀, hs₀_min⟩ := hmin
    have hs₀_eq : s₀ = 0 := le_antisymm (hglbS.2 hs₀_min) (hglbS.1 hs₀)
    obtain ⟨α₀, hα₀⟩ := hboundS s₀ hs₀
    have heq : ∀ α ≥ α₀, x' α = x := fun α hα ↦ sub_eq_zero.mp <|
      le_antisymm ((le_abs_self _).trans (hs₀_eq ▸ hα₀ α hα))
        (neg_nonpos.mp ((neg_le_abs _).trans (hs₀_eq ▸ hα₀ α hα)))
    refine orderTendsto_iff.mpr
      ⟨{0}, Set.singleton_nonempty 0, directedOn_singleton 0, isGLB_singleton, ?_⟩
    rintro _ rfl
    exact ⟨α₀, fun α hα ↦ by simp only [Function.comp_apply, heq α hα, sub_self, abs_zero, le_rfl]⟩
  · have hstrict : ∀ s ∈ S, ∃ s' ∈ S, s' < s := fun s hs ↦ by
      push Not at hmin
      obtain ⟨t, ht, hnotle⟩ := hmin s hs
      obtain ⟨s', hs', hs's, hs't⟩ := hdirS s hs t ht
      exact ⟨s', hs', lt_of_le_of_ne hs's fun hEq ↦ hnotle (hEq ▸ hs't)⟩
    let Δ := StrictOrderBallIndex S x
    let _ : Preorder Δ :=
      { le := fun p q ↦ q.bound < p.bound ∨ p = q
        le_refl := fun _ ↦ Or.inr rfl
        le_trans := fun p q r hpq hqr ↦ hpq.elim
          (fun hpq ↦ hqr.elim (fun hqr ↦ Or.inl (hqr.trans hpq)) fun hEq ↦ hEq ▸ Or.inl hpq)
          fun hEq ↦ hEq ▸ hqr }
    have hneΔ : Nonempty Δ := ⟨⟨s₁, x, hs₁, by simp [hglbS.1 hs₁]⟩⟩
    have hdirΔ : IsDirectedOrder Δ := ⟨fun p q ↦ by
      obtain ⟨s₂, hs₂, h₂p, h₂q⟩ := hdirS _ p.bound_mem _ q.bound_mem
      obtain ⟨s₃, hs₃, h₃₂⟩ := hstrict s₂ hs₂
      exact ⟨⟨s₃, x, hs₃, by simp [hglbS.1 hs₃]⟩,
        Or.inl (lt_of_lt_of_le h₃₂ h₂p), Or.inl (lt_of_lt_of_le h₃₂ h₂q)⟩⟩
    have hnet : OrderTendsto (fun p : Δ ↦ p.val) x := orderTendsto_iff.mpr
      ⟨S, ⟨s₁, hs₁⟩, hdirS, hglbS, fun s hs ↦ ⟨⟨s, x, hs, by simp [hglbS.1 hs]⟩, fun p hp ↦
        p.abs_sub_le.trans (hp.elim le_of_lt fun hEq ↦ hEq ▸ le_rfl)⟩⟩
    obtain ⟨W, hWne, hWdir, hWglb, hWbound⟩ := orderTendsto_iff.mp (hoc.orderTendsto hnet)
    refine orderTendsto_iff.mpr ⟨W, hWne, hWdir, hWglb, fun w₀ hw₀ ↦ ?_⟩
    obtain ⟨p₀, hp₀⟩ := hWbound w₀ hw₀
    obtain ⟨s', hs', hs'₀⟩ := hstrict p₀.bound p₀.bound_mem
    obtain ⟨α₀, hα₀⟩ := hboundS s' hs'
    refine ⟨α₀, fun α hα ↦ abs_le'.mpr ⟨?_, ?_⟩⟩
    · dsimp only [Function.comp_apply]; rw [sub_le_iff_le_add]
      refine (PopovMap.isLUB_posPart_apply T (x' α)).2 ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨u, hu_abs, hTw⟩ := exists_abs_sub_le_and_apply_sub_posPart_le T (hppp w) hw
      have hTu_w₀ : |T u - T x| ≤ w₀ := hp₀ ⟨s', u, hs', hu_abs.trans (hα₀ α hα)⟩ (Or.inl hs'₀)
      exact sub_le_iff_le_add.mp (hTw.trans ((le_abs_self (T u - T x)).trans hTu_w₀))
    · dsimp only [Function.comp_apply]; rw [neg_sub, sub_le_iff_le_add]
      refine (PopovMap.isLUB_posPart_apply T x).2 ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz_abs, hTy⟩ :=
        exists_abs_sub_le_and_apply_sub_posPart_le_symm (x' := x' α) T (hppp y) hy
      have hTz_w₀ : |T z - T x| ≤ w₀ := hp₀ ⟨s', z, hs', hz_abs.trans (hα₀ α hα)⟩ (Or.inl hs'₀)
      have hTx_Tz : T x - T z ≤ |T z - T x| := by
        simpa only [neg_sub] using neg_le_abs (T z - T x)
      exact sub_le_iff_le_add.mp (hTy.trans (hTx_Tz.trans hTz_w₀))

/-- The negative part `T⁻` of an order-continuous Popov operator on a Riesz space with the
principal projection property is order continuous. -/
theorem PopovMap.isOrderContinuous_negPart (hppp : HasPrincipalProjectionProperty E)
    (T : PopovMap E F) (hoc : IsOrderContinuous (T : E → F)) :
    IsOrderContinuous ((T⁻ : PopovMap E F) : E → F) := by
  rw [← posPart_neg]
  exact PopovMap.isOrderContinuous_posPart hppp (-T)
    (isOrderContinuous_iff.mpr fun _ _ _ _ z a hz ↦ (hoc.orderTendsto hz).neg)

/-- The modulus `|T|` of an order-continuous Popov operator on a Riesz space with the principal
projection property is order continuous. -/
theorem PopovMap.isOrderContinuous_abs (hppp : HasPrincipalProjectionProperty E)
    (T : PopovMap E F) (hoc : IsOrderContinuous (T : E → F)) :
    IsOrderContinuous ((|T| : PopovMap E F) : E → F) := by
  have hp := PopovMap.isOrderContinuous_posPart hppp T hoc
  have hn := PopovMap.isOrderContinuous_negPart hppp T hoc
  rw [← posPart_add_negPart T, PopovMap.coe_add]
  exact isOrderContinuous_iff.mpr fun _ _ _ _ z a hz ↦ (hp.orderTendsto hz).add (hn.orderTendsto hz)

/-- Binary suprema `S ⊔ T` of order-continuous Popov operators on a Riesz space with the principal
projection property are order continuous. -/
theorem PopovMap.isOrderContinuous_sup (hppp : HasPrincipalProjectionProperty E)
    (S T : PopovMap E F) (hS : IsOrderContinuous (S : E → F))
    (hT : IsOrderContinuous (T : E → F)) :
    IsOrderContinuous (((S ⊔ T : PopovMap E F)) : E → F) := by
  have hp := PopovMap.isOrderContinuous_posPart hppp (S - T)
    (isOrderContinuous_iff.mpr fun _ _ _ _ z a hz ↦ (hS.orderTendsto hz).sub (hT.orderTendsto hz))
  rw [sup_eq_add_posPart_sub, PopovMap.coe_add]
  exact isOrderContinuous_iff.mpr fun _ _ _ _ z a hz ↦ (hT.orderTendsto hz).add (hp.orderTendsto hz)

/-- Binary infima `S ⊓ T` of order-continuous Popov operators on a Riesz space with the principal
projection property are order continuous. -/
theorem PopovMap.isOrderContinuous_inf (hppp : HasPrincipalProjectionProperty E)
    (S T : PopovMap E F) (hS : IsOrderContinuous (S : E → F))
    (hT : IsOrderContinuous (T : E → F)) :
    IsOrderContinuous (((S ⊓ T : PopovMap E F)) : E → F) := by
  have hsup := PopovMap.isOrderContinuous_sup hppp (-S) (-T)
    (isOrderContinuous_iff.mpr fun _ _ _ _ z a hz ↦ (hS.orderTendsto hz).neg)
    (isOrderContinuous_iff.mpr fun _ _ _ _ z a hz ↦ (hT.orderTendsto hz).neg)
  rw [show S ⊓ T = -(-S ⊔ -T) by rw [neg_sup, neg_neg, neg_neg], PopovMap.coe_neg]
  exact isOrderContinuous_iff.mpr fun _ _ _ _ z a hz ↦ (hsup.orderTendsto hz).neg

/-- For an order-continuous abstract Uryson operator `T : UrysonMap E F` on a Riesz space with the
principal projection property, `T⁺` is order continuous. -/
theorem UrysonMap.isOrderContinuous_posPart (hppp : HasPrincipalProjectionProperty E)
    (T : UrysonMap E F) (hoc : IsOrderContinuous (T : E → F)) :
    IsOrderContinuous ((T⁺ : UrysonMap E F) : E → F) :=
  PopovMap.isOrderContinuous_posPart hppp (UrysonMap.toPopov T) hoc

/-- For an order-continuous abstract Uryson operator `T : UrysonMap E F` on a Riesz space with the
principal projection property, `T⁻` is order continuous. -/
theorem UrysonMap.isOrderContinuous_negPart (hppp : HasPrincipalProjectionProperty E)
    (T : UrysonMap E F) (hoc : IsOrderContinuous (T : E → F)) :
    IsOrderContinuous ((T⁻ : UrysonMap E F) : E → F) :=
  PopovMap.isOrderContinuous_negPart hppp (UrysonMap.toPopov T) hoc

/-- For an order-continuous abstract Uryson operator `T : UrysonMap E F` on a Riesz space with the
principal projection property, `|T|` is order continuous. -/
theorem UrysonMap.isOrderContinuous_abs (hppp : HasPrincipalProjectionProperty E)
    (T : UrysonMap E F) (hoc : IsOrderContinuous (T : E → F)) :
    IsOrderContinuous ((|T| : UrysonMap E F) : E → F) :=
  PopovMap.isOrderContinuous_abs hppp (UrysonMap.toPopov T) hoc

/-- Binary suprema `S ⊔ T` of order-continuous Uryson operators on a Riesz space with the principal
projection property are order continuous. -/
theorem UrysonMap.isOrderContinuous_sup (hppp : HasPrincipalProjectionProperty E)
    (S T : UrysonMap E F) (hS : IsOrderContinuous (S : E → F))
    (hT : IsOrderContinuous (T : E → F)) :
    IsOrderContinuous (((S ⊔ T : UrysonMap E F)) : E → F) :=
  PopovMap.isOrderContinuous_sup hppp (UrysonMap.toPopov S) (UrysonMap.toPopov T) hS hT

/-- Binary infima `S ⊓ T` of order-continuous Uryson operators on a Riesz space with the principal
projection property are order continuous. -/
theorem UrysonMap.isOrderContinuous_inf (hppp : HasPrincipalProjectionProperty E)
    (S T : UrysonMap E F) (hS : IsOrderContinuous (S : E → F))
    (hT : IsOrderContinuous (T : E → F)) :
    IsOrderContinuous (((S ⊓ T : UrysonMap E F)) : E → F) :=
  PopovMap.isOrderContinuous_inf hppp (UrysonMap.toPopov S) (UrysonMap.toPopov T) hS hT

end BandProjectionInequality
end OrderContinuousModulus

/-! ### Section 4: Non-Vacuity and Nonlinear Modulus Witnesses on `ℝ` -/

section Witnesses

/-- Identity Uryson operator `x ↦ x` on `ℝ`. -/
def idUrysonReal : UrysonMap ℝ ℝ where
  toFun x := x
  map_add_of_disjoint' := IsOrthogonallyAdditive.of_linearMap LinearMap.id
  isOrderBounded' := fun _ hS ↦ by simpa using hS

@[simp, grind =] lemma idUrysonReal_apply (x : ℝ) : idUrysonReal x = x := rfl

private lemma frag_set_real (x : ℝ) : {y : ℝ | IsFragment y x} = {0, x} := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · by_cases hx : x = 0
    · subst hx; exact Or.inl ((isFragment_zero y).antisymm hy)
    · exact (isAtom_of_linearOrder hx).toIsWeakAtom.2 hy
  · rintro (rfl | rfl)
    · exact isFragment_zero x
    · exact isFragment_self y

/-- Positive witness: in `UrysonMap ℝ ℝ`, the positive part of `idUrysonReal` evaluates to `x⁺`. -/
theorem posPart_idUrysonReal_apply (x : ℝ) : (idUrysonReal⁺) x = x⁺ := by
  simp only [UrysonMap.posPart_apply, frag_set_real, Set.image_pair, idUrysonReal_apply,
    csSup_pair, sup_comm]
  rfl

/-- Modulus witness: in `UrysonMap ℝ ℝ`, the modulus `|idUrysonReal|` of the linear identity map
evaluates to the nonlinear absolute-value function `|x|`. -/
theorem abs_idUrysonReal_apply (x : ℝ) : |idUrysonReal| x = |x| := by
  have hneg : (idUrysonReal⁻) x = x⁻ := by
    rw [← posPart_neg]
    simp only [UrysonMap.posPart_apply, frag_set_real, Set.image_pair, UrysonMap.neg_apply,
      idUrysonReal_apply, neg_zero, csSup_pair, sup_comm]
    rfl
  rw [UrysonMap.abs_apply_eq_add, posPart_idUrysonReal_apply, hneg, posPart_add_negPart]

/-- Nonlinearity witness: although `idUrysonReal` is linear, its Uryson modulus `|idUrysonReal|`
is genuinely nonlinear (`|idUrysonReal| (1 + (-1)) ≠ |idUrysonReal| 1 + |idUrysonReal| (-1)`). -/
theorem abs_idUrysonReal_not_additive :
    |idUrysonReal| (1 + (-1)) ≠ |idUrysonReal| 1 + |idUrysonReal| (-1) := by
  simp only [abs_idUrysonReal_apply]; norm_num

/-- Active non-vacuity witness for Mykhaylyuk–Popov: `|idUrysonReal|` on `ℝ` is order continuous. -/
theorem isOrderContinuous_abs_idUrysonReal :
    IsOrderContinuous ((|idUrysonReal| : UrysonMap ℝ ℝ) : ℝ → ℝ) :=
  UrysonMap.isOrderContinuous_abs hasPrincipalProjectionProperty_real idUrysonReal
    isOrderContinuous_id_real

/-- Modulus witness on `PopovMap ℝ ℝ`: `|invPopovReal| x = |x|⁻¹`. -/
theorem abs_invPopovReal_apply (x : ℝ) : |invPopovReal| x = |x|⁻¹ := by
  have hp : (invPopovReal⁺) x = (x⁻¹)⁺ := by
    simp only [PopovMap.posPart_apply, frag_set_real, Set.image_pair, invPopovReal_apply,
      inv_zero, csSup_pair, sup_comm]
    rfl
  have hn : (invPopovReal⁻) x = (x⁻¹)⁻ := by
    simp only [PopovMap.negPart_apply_eq_sSup_neg, frag_set_real, Set.image_pair,
      invPopovReal_apply, inv_zero, neg_zero, csSup_pair, sup_comm]
    rfl
  rw [PopovMap.abs_apply_eq_add, hp, hn, posPart_add_negPart, abs_inv]
end Witnesses

end VectorLattice
