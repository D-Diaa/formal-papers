module

public import TauCeti.NumberTheory.NumericalSemigroup.Basic

/-!
# Generalized Numerical Semigroups: Gaps, Genus, Frobenius and Ordinary Semigroups, and Axis Slices

A *generalized numerical semigroup* (GNS) in `ι → ℕ` is an additive submonoid `S` of `ι → ℕ`
whose complement `gnsGaps S = (S : Set (ι → ℕ))ᶜ` is finite. Its *genus* `gnsGenus S` is the
cardinality of `gnsGaps S`.

This module develops the foundational interface for generalized numerical semigroups in
`namespace PaperLib.AddSubmonoid`, aligned with the one-dimensional numerical semigroup API in
`TauCeti.NumberTheory.NumericalSemigroup.Basic`:
- finite-complement predicate `IsGeneralizedNumerical`, gap set `gnsGaps`, genus `gnsGenus`,
  and equivalence with `IsNumericalSemigroup` and `numericalGenus` over a unique index `[Unique ι]`;
- integer-guarded lower boxes `gnsLowerBox` avoiding `ℕ` truncated subtraction when shifting
  coordinates by `-1`, together with product cardinality formulas over `[Fintype ι]`;
- componentwise least upper bound `gnsLub` of gap and subset families in `ι → ℕ`;
- the semigroup partial order `GnsLE` (`α ≤_S β ↔ ∃ s ∈ S, α + s = β`);
- Frobenius generalized numerical semigroups `IsFrobeniusGNS` (unique maximal gap) and their
  characterizations via `IsGreatest` and `gnsLub (gnsGaps S) ∈ gnsGaps S`;
- ordinary generalized numerical semigroups `ordinaryGNSOfBound` and `IsOrdinaryGNS`, with
  closed-form gap set, genus `(∏ i, (s i + 1)) - 1`, and Frobenius property for `s ≠ 0`;
- axis-supported sets `IsInGnsAxes` and coordinate-axis slices `gnsAxisSlice`, proving that
  each slice of a GNS is a numerical semigroup and decomposing the genus as the sum of axis-slice
  genera when all gaps lie on the coordinate axes;
- concrete two-dimensional benchmark witnesses on `Fin 2 → ℕ` separating ordinary/Frobenius GNSs,
  non-Frobenius non-ordinary GNSs, and submonoids of infinite complement.

## Main declarations

- `PaperLib.AddSubmonoid.IsGeneralizedNumerical`, `PaperLib.AddSubmonoid.gnsGaps`,
  `PaperLib.AddSubmonoid.gnsGenus`: generalized numerical semigroups in `ι → ℕ`, their gap sets,
  and their genus.
- `PaperLib.AddSubmonoid.isNumericalSemigroup_map_piUnique_iff`,
  `PaperLib.AddSubmonoid.isGeneralizedNumerical_comap_piUnique_iff`,
  `PaperLib.AddSubmonoid.numericalGenus_map_piUnique`,
  `PaperLib.AddSubmonoid.gnsGenus_comap_piUnique`:
  one-dimensional equivalence with `AddSubmonoid.IsNumericalSemigroup` and `numericalGenus`.
- `PaperLib.AddSubmonoid.gnsLowerBox`, `PaperLib.AddSubmonoid.ncard_Iic_pi_nat`,
  `PaperLib.AddSubmonoid.ncard_gnsLowerBox_sub_one`:
  integer-guarded lower boxes and box cardinalities.
- `PaperLib.AddSubmonoid.gnsLub`, `PaperLib.AddSubmonoid.gnsLub_le_iff`,
  `PaperLib.AddSubmonoid.exists_mem_eq_gnsLub_apply`:
  componentwise least upper bound on `Set (ι → ℕ)`.
- `PaperLib.AddSubmonoid.GnsLE`, `PaperLib.AddSubmonoid.IsFrobeniusGNS`,
  `PaperLib.AddSubmonoid.isFrobeniusGNS_iff_isGreatest_gnsGaps`,
  `PaperLib.AddSubmonoid.isFrobeniusGNS_iff_gnsLub_mem_gnsGaps`:
  semigroup order and Frobenius GNSs.
- `PaperLib.AddSubmonoid.ordinaryGNSOfBound`, `PaperLib.AddSubmonoid.IsOrdinaryGNS`,
  `PaperLib.AddSubmonoid.gnsGenus_ordinaryGNSOfBound`,
  `PaperLib.AddSubmonoid.isFrobeniusGNS_ordinaryGNSOfBound`:
  ordinary generalized numerical semigroups.
- `PaperLib.AddSubmonoid.IsInGnsAxes`, `PaperLib.AddSubmonoid.gnsAxisSlice`,
  `PaperLib.AddSubmonoid.IsGeneralizedNumerical.isNumericalSemigroup_gnsAxisSlice`,
  `PaperLib.AddSubmonoid.gnsGenus_eq_sum_numericalGenus_gnsAxisSlice`:
  axis-supported gaps and axis slices.
- `PaperLib.AddSubmonoid.gnsUnitAxesCompl`,
  `PaperLib.AddSubmonoid.gnsGenus_ordinaryGNSOfBound_one_one`,
  `PaperLib.AddSubmonoid.not_isFrobeniusGNS_gnsUnitAxesCompl`,
  `PaperLib.AddSubmonoid.not_isOrdinaryGNS_gnsUnitAxesCompl`,
  `PaperLib.AddSubmonoid.not_isGeneralizedNumerical_closure_single_e0`:
  two-dimensional benchmark witnesses.
-/

public section

open AddSubmonoid

namespace PaperLib.AddSubmonoid

section Basic

variable {ι : Type*}

/-- An additive submonoid of `ι → ℕ` is a *generalized numerical semigroup* if its complement in
`ι → ℕ` is finite. -/
@[expose]
def IsGeneralizedNumerical (S : AddSubmonoid (ι → ℕ)) : Prop := (S : Set (ι → ℕ))ᶜ.Finite

/-- Definitional unfolding of `PaperLib.AddSubmonoid.IsGeneralizedNumerical`. -/
theorem isGeneralizedNumerical_def (S : AddSubmonoid (ι → ℕ)) :
    IsGeneralizedNumerical S ↔ (S : Set (ι → ℕ))ᶜ.Finite := Iff.rfl

/-- The full submonoid `⊤ : AddSubmonoid (ι → ℕ)` is a generalized numerical semigroup. -/
@[simp]
theorem isGeneralizedNumerical_top : IsGeneralizedNumerical (⊤ : AddSubmonoid (ι → ℕ)) := by
  simp [IsGeneralizedNumerical]

/-- The set of *gaps* (or *holes*) of an additive submonoid `S` of `ι → ℕ`, defined as its
complement `(S : Set (ι → ℕ))ᶜ`. -/
@[expose]
def gnsGaps (S : AddSubmonoid (ι → ℕ)) : Set (ι → ℕ) := (S : Set (ι → ℕ))ᶜ

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsGaps`. -/
theorem gnsGaps_def (S : AddSubmonoid (ι → ℕ)) : gnsGaps S = (S : Set (ι → ℕ))ᶜ := rfl

/-- A point belongs to `gnsGaps S` if and only if it does not belong to `S`. -/
@[simp, grind =]
theorem mem_gnsGaps {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ} : x ∈ gnsGaps S ↔ x ∉ S := Iff.rfl

/-- Zero is never a gap of an additive submonoid of `ι → ℕ`. -/
theorem zero_notMem_gnsGaps (S : AddSubmonoid (ι → ℕ)) : (0 : ι → ℕ) ∉ gnsGaps S := by
  simp [S.zero_mem]

/-- The full submonoid `⊤ : AddSubmonoid (ι → ℕ)` has empty gap set. -/
@[simp]
theorem gnsGaps_top : gnsGaps (⊤ : AddSubmonoid (ι → ℕ)) = ∅ := by
  ext x
  simp

/-- A generalized numerical semigroup has finitely many gaps. -/
theorem IsGeneralizedNumerical.finite_gnsGaps {S : AddSubmonoid (ι → ℕ)}
    (h : IsGeneralizedNumerical S) : (gnsGaps S).Finite := h

/-- The gap set of `S` is empty if and only if `S = ⊤`. -/
@[simp]
theorem gnsGaps_eq_empty_iff {S : AddSubmonoid (ι → ℕ)} : gnsGaps S = ∅ ↔ S = ⊤ := by
  rw [Set.eq_empty_iff_forall_notMem, eq_top_iff]
  exact ⟨fun h x _ ↦ Classical.not_not.mp (h x), fun h x hx ↦ hx (h (Set.mem_univ x))⟩

/-- The gap set of `S` is nonempty if and only if `S ≠ ⊤`. -/
theorem gnsGaps_nonempty_iff_ne_top {S : AddSubmonoid (ι → ℕ)} :
    (gnsGaps S).Nonempty ↔ S ≠ ⊤ := by
  rw [Set.nonempty_iff_ne_empty, Ne, gnsGaps_eq_empty_iff]

/-- The *genus* of an additive submonoid `S` of `ι → ℕ`, counting `gnsGaps S` via `Set.ncard`
(and taking value `0` if `gnsGaps S` is infinite). -/
@[expose]
noncomputable def gnsGenus (S : AddSubmonoid (ι → ℕ)) : ℕ := (gnsGaps S).ncard

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsGenus`. -/
theorem gnsGenus_def (S : AddSubmonoid (ι → ℕ)) : gnsGenus S = (gnsGaps S).ncard := rfl

/-- The full submonoid `⊤ : AddSubmonoid (ι → ℕ)` has genus zero. -/
@[simp]
theorem gnsGenus_top : gnsGenus (⊤ : AddSubmonoid (ι → ℕ)) = 0 := by
  simp [gnsGenus_def]

/-- For a generalized numerical semigroup `S`, the genus vanishes if and only if `S = ⊤`. -/
@[simp]
theorem gnsGenus_eq_zero_iff {S : AddSubmonoid (ι → ℕ)} (h : IsGeneralizedNumerical S) :
    gnsGenus S = 0 ↔ S = ⊤ := by
  rw [gnsGenus_def, Set.ncard_eq_zero h.finite_gnsGaps, gnsGaps_eq_empty_iff]

/-- For a generalized numerical semigroup `S`, the genus is positive if and only if `S ≠ ⊤`. -/
theorem gnsGenus_pos_iff_ne_top {S : AddSubmonoid (ι → ℕ)} (h : IsGeneralizedNumerical S) :
    0 < gnsGenus S ↔ S ≠ ⊤ := by
  rw [Nat.pos_iff_ne_zero, Ne, gnsGenus_eq_zero_iff h]

end Basic

section OneDimensionalBridge

variable {ι : Type*} [Unique ι]

private theorem numericalGaps_map_piUnique (S : AddSubmonoid (ι → ℕ)) :
    (S.map (AddEquiv.piUnique (fun _ : ι ↦ ℕ)).toAddMonoidHom).numericalGaps =
      (AddEquiv.piUnique (fun _ : ι ↦ ℕ)) '' gnsGaps S := by
  let e := AddEquiv.piUnique (fun _ : ι ↦ ℕ)
  ext n
  rw [mem_numericalGaps]
  constructor
  · intro hn
    refine ⟨e.symm n, ?_, e.apply_symm_apply n⟩
    rw [mem_gnsGaps]
    intro hmem
    exact hn ⟨e.symm n, hmem, e.apply_symm_apply n⟩
  · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyeq⟩
    have hxy : y = x := e.injective hyeq
    exact hx (hxy ▸ hy)

private theorem gnsGaps_comap_piUnique (T : AddSubmonoid ℕ) :
    gnsGaps (T.comap (AddEquiv.piUnique (fun _ : ι ↦ ℕ)).toAddMonoidHom) =
      (AddEquiv.piUnique (fun _ : ι ↦ ℕ)).symm '' T.numericalGaps := by
  let e := AddEquiv.piUnique (fun _ : ι ↦ ℕ)
  ext x
  rw [mem_gnsGaps, mem_comap, AddEquiv.coe_toAddMonoidHom]
  constructor
  · intro hx
    exact ⟨e x, (mem_numericalGaps T).mpr hx, e.symm_apply_apply x⟩
  · rintro ⟨n, hn, rfl⟩ hmem
    rw [e.apply_symm_apply] at hmem
    exact ((mem_numericalGaps T).mp hn) hmem

/-- Over a unique index `[Unique ι]`, mapping `S : AddSubmonoid (ι → ℕ)` along
`AddEquiv.piUnique` yields a numerical semigroup if and only if `S` is a generalized numerical
semigroup. -/
theorem isNumericalSemigroup_map_piUnique_iff (S : AddSubmonoid (ι → ℕ)) :
    (S.map (AddEquiv.piUnique (fun _ : ι ↦ ℕ)).toAddMonoidHom).IsNumericalSemigroup ↔
      IsGeneralizedNumerical S := by
  let e := AddEquiv.piUnique (fun _ : ι ↦ ℕ)
  have hcompl :
      ((S.map e.toAddMonoidHom : Set ℕ)ᶜ) = e '' (S : Set (ι → ℕ))ᶜ := by
    ext n
    change n ∉ S.map e.toAddMonoidHom ↔ n ∈ e '' gnsGaps S
    rw [← mem_numericalGaps, numericalGaps_map_piUnique]
  rw [isNumericalSemigroup_def, isGeneralizedNumerical_def, hcompl]
  exact Set.finite_image_iff e.injective.injOn

/-- Over a unique index `[Unique ι]`, pulling back `T : AddSubmonoid ℕ` along
`AddEquiv.piUnique` yields a generalized numerical semigroup if and only if `T` is a numerical
semigroup. -/
theorem isGeneralizedNumerical_comap_piUnique_iff (T : AddSubmonoid ℕ) :
    IsGeneralizedNumerical (T.comap (AddEquiv.piUnique (fun _ : ι ↦ ℕ)).toAddMonoidHom) ↔
      T.IsNumericalSemigroup := by
  let e := AddEquiv.piUnique (fun _ : ι ↦ ℕ)
  have hcompl :
      ((T.comap e.toAddMonoidHom : Set (ι → ℕ))ᶜ) = e.symm '' (T : Set ℕ)ᶜ := by
    ext x
    change x ∈ gnsGaps (T.comap e.toAddMonoidHom) ↔ x ∈ e.symm '' (T : Set ℕ)ᶜ
    rw [gnsGaps_comap_piUnique]
    simp only [Set.mem_image, Set.mem_compl_iff, SetLike.mem_coe, ← mem_numericalGaps]
    rfl
  rw [isGeneralizedNumerical_def, isNumericalSemigroup_def, hcompl]
  exact Set.finite_image_iff e.symm.injective.injOn

/-- Over a unique index `[Unique ι]`, the `numericalGenus` of `S.map AddEquiv.piUnique` equals
`gnsGenus S`. -/
theorem numericalGenus_map_piUnique (S : AddSubmonoid (ι → ℕ)) :
    (S.map (AddEquiv.piUnique (fun _ : ι ↦ ℕ)).toAddMonoidHom).numericalGenus = gnsGenus S := by
  rw [numericalGenus_def, gnsGenus_def, numericalGaps_map_piUnique]
  exact Set.ncard_image_of_injective (gnsGaps S) (AddEquiv.piUnique (fun _ : ι ↦ ℕ)).injective

/-- Over a unique index `[Unique ι]`, the `gnsGenus` of `T.comap AddEquiv.piUnique` equals
`T.numericalGenus`. -/
theorem gnsGenus_comap_piUnique (T : AddSubmonoid ℕ) :
    gnsGenus (T.comap (AddEquiv.piUnique (fun _ : ι ↦ ℕ)).toAddMonoidHom) =
      T.numericalGenus := by
  rw [gnsGenus_def, numericalGenus_def, gnsGaps_comap_piUnique]
  exact Set.ncard_image_of_injective T.numericalGaps
    (AddEquiv.piUnique (fun _ : ι ↦ ℕ)).symm.injective

end OneDimensionalBridge

section LowerBox

variable {ι : Type*}

/-- The integer-guarded lower box `{a : ι → ℕ | ∀ i, (a i : ℤ) ≤ z i}`, which becomes empty
whenever any coordinate of `z` is negative rather than truncating in `ℕ`. -/
@[expose]
def gnsLowerBox (z : ι → ℤ) : Set (ι → ℕ) := {a : ι → ℕ | ∀ i, (a i : ℤ) ≤ z i}

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsLowerBox`. -/
theorem gnsLowerBox_def (z : ι → ℤ) :
    gnsLowerBox z = {a : ι → ℕ | ∀ i, (a i : ℤ) ≤ z i} := rfl

/-- Membership in `gnsLowerBox z` holds iff each coordinate of `a` is bounded above by `z i` in
`ℤ`. -/
@[simp, grind =]
theorem mem_gnsLowerBox {z : ι → ℤ} {a : ι → ℕ} :
    a ∈ gnsLowerBox z ↔ ∀ i, (a i : ℤ) ≤ z i := Iff.rfl

/-- At a cast natural-number bound `α : ι → ℕ`, `gnsLowerBox` coincides with `Set.Iic α`. -/
@[simp]
theorem gnsLowerBox_natCast (α : ι → ℕ) :
    gnsLowerBox (fun i ↦ (α i : ℤ)) = Set.Iic α := by
  ext a
  simp [Pi.le_def]

/-- Membership in the shifted lower box `gnsLowerBox (fun i ↦ (x i : ℤ) - 1)` is equivalent to
`a + 1 ≤ x` in `ι → ℕ`. -/
@[simp high]
theorem mem_gnsLowerBox_sub_one {x a : ι → ℕ} :
    a ∈ gnsLowerBox (fun i ↦ (x i : ℤ) - 1) ↔ a + 1 ≤ x := by
  rw [mem_gnsLowerBox, Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.add_apply, Pi.one_apply]
  omega

/-- Coordinatewise strict-inequality form of membership in
`gnsLowerBox (fun i ↦ (x i : ℤ) - 1)`. -/
theorem mem_gnsLowerBox_sub_one_iff_lt {x a : ι → ℕ} :
    a ∈ gnsLowerBox (fun i ↦ (x i : ℤ) - 1) ↔ ∀ i, a i < x i := by
  rw [mem_gnsLowerBox]
  exact forall_congr' fun i ↦ by omega

/-- Zero belongs to `gnsLowerBox (fun i ↦ (x i : ℤ) - 1)` if and only if `1 ≤ x i` for all `i`. -/
theorem zero_mem_gnsLowerBox_sub_one_iff {x : ι → ℕ} :
    0 ∈ gnsLowerBox (fun i ↦ (x i : ℤ) - 1) ↔ ∀ i, 1 ≤ x i := by
  rw [mem_gnsLowerBox_sub_one_iff_lt]
  exact forall_congr' fun i ↦ by simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- If `x` vanishes at some coordinate `i`, then `gnsLowerBox (fun j ↦ (x j : ℤ) - 1)` is empty. -/
theorem gnsLowerBox_sub_one_eq_empty_of_eq_zero {x : ι → ℕ} {i : ι} (hi : x i = 0) :
    gnsLowerBox (fun j ↦ (x j : ℤ) - 1) = ∅ := by
  ext a
  simp only [mem_gnsLowerBox_sub_one_iff_lt, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨i, by omega⟩

/-- Over a finite index type `[Finite ι]`, every `gnsLowerBox z` is finite. -/
theorem finite_gnsLowerBox [Finite ι] (z : ι → ℤ) : (gnsLowerBox z).Finite := by
  classical
  cases nonempty_fintype ι
  refine (Set.finite_mem_finset (Fintype.piFinset fun i ↦ Finset.Iic (z i).toNat)).subset ?_
  intro a ha
  rw [Set.mem_ofPred_eq, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Iic]
  have hi := mem_gnsLowerBox.mp ha i
  omega

section Fintype

variable [Fintype ι]

/-- Over a finite index type `[Fintype ι]`, the principal lower interval `Set.Iic s` in `ι → ℕ`
has cardinality `∏ i, (s i + 1)`. -/
theorem ncard_Iic_pi_nat (s : ι → ℕ) : (Set.Iic s).ncard = ∏ i, (s i + 1) := by
  classical
  have hcoe : (Set.Iic s : Set (ι → ℕ)) = ↑(Fintype.piFinset fun i ↦ Finset.Iic (s i)) := by
    ext a
    simp [Pi.le_def]
  rw [hcoe, Set.ncard_coe_finset, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ Nat.card_Iic (s i)

/-- Over `[Fintype ι]`, if `1 ≤ c i` for every `i`, then
`gnsLowerBox (fun i ↦ (c i : ℤ) - 1)` has cardinality `∏ i, c i`. -/
theorem ncard_gnsLowerBox_sub_one {c : ι → ℕ} (hc : ∀ i, 1 ≤ c i) :
    (gnsLowerBox (fun i ↦ (c i : ℤ) - 1)).ncard = ∏ i, c i := by
  have hcast : (fun i ↦ (c i : ℤ) - 1) = fun i ↦ ((c i - 1 : ℕ) : ℤ) := by
    ext i
    have hi := hc i
    omega
  rw [hcast, gnsLowerBox_natCast, ncard_Iic_pi_nat]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi := hc i
  omega

end Fintype

end LowerBox

section Lub

variable {ι : Type*}

/-- Componentwise least upper bound of a subset `B : Set (ι → ℕ)`, defined coordinatewise by
`(gnsLub B) i = sSup ((fun β ↦ β i) '' B)`. -/
@[expose]
noncomputable def gnsLub (B : Set (ι → ℕ)) : ι → ℕ :=
  fun i ↦ sSup ((fun β : ι → ℕ ↦ β i) '' B)

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsLub`. -/
theorem gnsLub_def (B : Set (ι → ℕ)) :
    gnsLub B = fun i ↦ sSup ((fun β : ι → ℕ ↦ β i) '' B) := rfl

/-- Coordinatewise evaluation of `PaperLib.AddSubmonoid.gnsLub`. -/
@[simp, grind =]
theorem gnsLub_apply (B : Set (ι → ℕ)) (i : ι) :
    gnsLub B i = sSup ((fun β : ι → ℕ ↦ β i) '' B) := rfl

/-- Every element of a finite set `B : Set (ι → ℕ)` is bounded above by `gnsLub B`. -/
theorem le_gnsLub {B : Set (ι → ℕ)} (hfin : B.Finite) {b : ι → ℕ} (hb : b ∈ B) :
    b ≤ gnsLub B := by
  intro i
  rw [gnsLub_apply]
  exact le_csSup (hfin.image _).bddAbove ⟨b, hb, rfl⟩

/-- If `B : Set (ι → ℕ)` is nonempty, any upper bound of all elements of `B` bounds `gnsLub B`. -/
theorem gnsLub_le {B : Set (ι → ℕ)} (hne : B.Nonempty) {u : ι → ℕ} (hu : ∀ b ∈ B, b ≤ u) :
    gnsLub B ≤ u := by
  intro i
  rw [gnsLub_apply]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨b, hb, rfl⟩
  exact hu b hb i

/-- Universal property of `gnsLub B` as the least upper bound of a finite nonempty set
`B : Set (ι → ℕ)`. -/
theorem gnsLub_le_iff {B : Set (ι → ℕ)} (hfin : B.Finite) (hne : B.Nonempty) {u : ι → ℕ} :
    gnsLub B ≤ u ↔ ∀ b ∈ B, b ≤ u :=
  ⟨fun h _ hb ↦ (le_gnsLub hfin hb).trans h, gnsLub_le hne⟩

/-- Each coordinate `gnsLub B i` of a finite nonempty set `B : Set (ι → ℕ)` is attained by some
member of `B`. -/
theorem exists_mem_eq_gnsLub_apply {B : Set (ι → ℕ)} (hfin : B.Finite) (hne : B.Nonempty)
    (i : ι) : ∃ b ∈ B, b i = gnsLub B i := by
  have hmem : sSup ((fun β : ι → ℕ ↦ β i) '' B) ∈ (fun β : ι → ℕ ↦ β i) '' B :=
    Nat.sSup_mem (hne.image _) (hfin.image _).bddAbove
  simpa [gnsLub_apply] using hmem

/-- Monotonicity of `gnsLub` for nonempty `A ⊆ B` with `B` finite. -/
theorem gnsLub_mono {A B : Set (ι → ℕ)} (hne : A.Nonempty) (hfin : B.Finite) (hsub : A ⊆ B) :
    gnsLub A ≤ gnsLub B :=
  gnsLub_le hne fun _ ha ↦ le_gnsLub hfin (hsub ha)

end Lub

section SemigroupOrder

variable {ι : Type*}

/-- The semigroup partial order `α ≤_S β` induced by `S : AddSubmonoid (ι → ℕ)`, defined by
`∃ s ∈ S, α + s = β`. -/
@[expose]
def GnsLE (S : AddSubmonoid (ι → ℕ)) (α β : ι → ℕ) : Prop := ∃ s ∈ S, α + s = β

/-- Definitional unfolding of `PaperLib.AddSubmonoid.GnsLE`. -/
theorem gnsLE_def (S : AddSubmonoid (ι → ℕ)) (α β : ι → ℕ) :
    GnsLE S α β = (∃ s ∈ S, α + s = β) := rfl

/-- Characterization of `PaperLib.AddSubmonoid.GnsLE`. -/
@[grind =]
theorem gnsLE_iff {S : AddSubmonoid (ι → ℕ)} {α β : ι → ℕ} :
    GnsLE S α β ↔ ∃ s ∈ S, α + s = β := Iff.rfl

/-- Integer-difference characterization of `PaperLib.AddSubmonoid.GnsLE`: `α ≤_S β` holds iff
`β - α` in `ι → ℤ` is the cast of an element of `S`. -/
theorem gnsLE_iff_int_sub {S : AddSubmonoid (ι → ℕ)} {α β : ι → ℕ} :
    GnsLE S α β ↔ ∃ s ∈ S, (fun i ↦ (s i : ℤ)) = fun i ↦ (β i : ℤ) - (α i : ℤ) := by
  rw [gnsLE_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  simp only [funext_iff, Pi.add_apply]
  exact forall_congr' fun i ↦ by omega

/-- Reflexivity of `PaperLib.AddSubmonoid.GnsLE`. -/
theorem GnsLE.refl (S : AddSubmonoid (ι → ℕ)) (α : ι → ℕ) : GnsLE S α α :=
  ⟨0, S.zero_mem, add_zero α⟩

/-- Transitivity of `PaperLib.AddSubmonoid.GnsLE`. -/
theorem GnsLE.trans {S : AddSubmonoid (ι → ℕ)} {α β γ : ι → ℕ} (hαβ : GnsLE S α β)
    (hβγ : GnsLE S β γ) : GnsLE S α γ := by
  obtain ⟨s₁, hs₁, rfl⟩ := hαβ
  obtain ⟨s₂, hs₂, rfl⟩ := hβγ
  exact ⟨s₁ + s₂, S.add_mem hs₁ hs₂, (add_assoc α s₁ s₂).symm⟩

/-- Antisymmetry of `PaperLib.AddSubmonoid.GnsLE`. -/
theorem GnsLE.antisymm {S : AddSubmonoid (ι → ℕ)} {α β : ι → ℕ} (hαβ : GnsLE S α β)
    (hβα : GnsLE S β α) : α = β := by
  obtain ⟨s₁, -, rfl⟩ := hαβ
  obtain ⟨s₂, -, h⟩ := hβα
  ext i
  have hi := congr_fun h i
  dsimp only [Pi.add_apply] at hi
  simp only [Pi.add_apply]
  omega

/-- The semigroup partial order `GnsLE` refines the componentwise partial order `≤` on `ι → ℕ`. -/
theorem GnsLE.le {S : AddSubmonoid (ι → ℕ)} {α β : ι → ℕ} (h : GnsLE S α β) : α ≤ β := by
  obtain ⟨s, -, rfl⟩ := h
  intro i
  simp

end SemigroupOrder

section FrobeniusAndOrdinary

variable {ι : Type*}

/-- A generalized numerical semigroup `S` in `ι → ℕ` is a *Frobenius GNS* if `gnsGaps S` has a
unique maximal element with respect to the componentwise partial order `≤`. -/
@[expose]
def IsFrobeniusGNS (S : AddSubmonoid (ι → ℕ)) : Prop :=
  IsGeneralizedNumerical S ∧ ∃! f : ι → ℕ, Maximal (· ∈ gnsGaps S) f

/-- Definitional unfolding of `PaperLib.AddSubmonoid.IsFrobeniusGNS`. -/
theorem isFrobeniusGNS_def (S : AddSubmonoid (ι → ℕ)) :
    IsFrobeniusGNS S ↔ IsGeneralizedNumerical S ∧ ∃! f : ι → ℕ, Maximal (· ∈ gnsGaps S) f :=
  Iff.rfl

/-- The full submonoid `⊤ : AddSubmonoid (ι → ℕ)` is not a Frobenius GNS. -/
@[simp]
theorem not_isFrobeniusGNS_top : ¬ IsFrobeniusGNS (⊤ : AddSubmonoid (ι → ℕ)) := by
  rintro ⟨-, f, hf, -⟩
  exact Set.notMem_empty f (gnsGaps_top ▸ hf.prop)

/-- Every Frobenius GNS has positive genus. -/
theorem IsFrobeniusGNS.gnsGenus_pos {S : AddSubmonoid (ι → ℕ)} (h : IsFrobeniusGNS S) :
    0 < gnsGenus S := by
  rw [gnsGenus_pos_iff_ne_top h.1]
  rintro rfl
  exact not_isFrobeniusGNS_top h

/-- A generalized numerical semigroup `S` is Frobenius if and only if `gnsGaps S` admits a
greatest element with respect to `≤`. -/
theorem isFrobeniusGNS_iff_isGreatest_gnsGaps {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) :
    IsFrobeniusGNS S ↔ ∃ f, IsGreatest (gnsGaps S) f := by
  rw [isFrobeniusGNS_def, and_iff_right hS]
  constructor
  · rintro ⟨f, hf, huniq⟩
    refine ⟨f, hf.prop, fun x hx ↦ ?_⟩
    obtain ⟨m, hxm, hm⟩ := hS.finite_gnsGaps.exists_le_maximal hx
    exact (huniq m hm) ▸ hxm
  · rintro ⟨f, hf⟩
    refine ⟨f, hf.maximal, fun g hg ↦ ?_⟩
    exact le_antisymm (hf.2 hg.1) (hg.2 hf.1 (hf.2 hg.1))

/-- A generalized numerical semigroup `S` is Frobenius if and only if the componentwise least
upper bound `gnsLub (gnsGaps S)` belongs to `gnsGaps S`. -/
theorem isFrobeniusGNS_iff_gnsLub_mem_gnsGaps {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) :
    IsFrobeniusGNS S ↔ gnsLub (gnsGaps S) ∈ gnsGaps S := by
  rw [isFrobeniusGNS_iff_isGreatest_gnsGaps hS]
  constructor
  · rintro ⟨f, hf_mem, hf_ge⟩
    have heq : gnsLub (gnsGaps S) = f :=
      le_antisymm (gnsLub_le ⟨f, hf_mem⟩ hf_ge) (le_gnsLub hS.finite_gnsGaps hf_mem)
    exact heq ▸ hf_mem
  · intro hlub
    exact ⟨gnsLub (gnsGaps S), hlub, fun b hb ↦ le_gnsLub hS.finite_gnsGaps hb⟩

/-- The *ordinary* additive submonoid `{0} ∪ (Set.Iic s)ᶜ` of `ι → ℕ` associated to an upper
bound vector `s : ι → ℕ`. -/
@[expose]
def ordinaryGNSOfBound (s : ι → ℕ) : AddSubmonoid (ι → ℕ) where
  carrier := {0} ∪ (Set.Iic s)ᶜ
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ha) hb
    · simpa using hb
    · refine Or.inr fun hab ↦ ha (Set.mem_Iic.mpr ?_)
      exact fun k ↦ (Nat.le_add_right (a k) (b k)).trans (Set.mem_Iic.mp hab k)

/-- Definitional unfolding of `PaperLib.AddSubmonoid.ordinaryGNSOfBound` on its carrier. -/
theorem ordinaryGNSOfBound_def (s : ι → ℕ) :
    (ordinaryGNSOfBound s).carrier = {0} ∪ (Set.Iic s)ᶜ := rfl

/-- An element `x` belongs to `ordinaryGNSOfBound s` if and only if `x = 0` or `¬ x ≤ s`. -/
@[simp, grind =]
theorem mem_ordinaryGNSOfBound {s x : ι → ℕ} :
    x ∈ ordinaryGNSOfBound s ↔ x = 0 ∨ ¬ x ≤ s := by
  simp [ordinaryGNSOfBound]

/-- Set coercion of `ordinaryGNSOfBound s`. -/
@[simp]
theorem coe_ordinaryGNSOfBound (s : ι → ℕ) :
    (ordinaryGNSOfBound s : Set (ι → ℕ)) = {0} ∪ (Set.Iic s)ᶜ := rfl

/-- The gaps of `ordinaryGNSOfBound s` are precisely the nonzero elements of `Set.Iic s`. -/
@[simp]
theorem gnsGaps_ordinaryGNSOfBound (s : ι → ℕ) :
    gnsGaps (ordinaryGNSOfBound s) = Set.Iic s \ {0} := by
  ext x
  simp [and_comm]

/-- For the zero bound, `ordinaryGNSOfBound 0` is the full submonoid `⊤`. -/
@[simp]
theorem ordinaryGNSOfBound_zero : ordinaryGNSOfBound (0 : ι → ℕ) = ⊤ := by
  ext x
  simp [em]

/-- `ordinaryGNSOfBound s` equals `⊤` if and only if `s = 0`. -/
@[simp]
theorem ordinaryGNSOfBound_eq_top_iff {s : ι → ℕ} : ordinaryGNSOfBound s = ⊤ ↔ s = 0 := by
  constructor
  · intro h
    have hs : s ∈ ordinaryGNSOfBound s := by simp [h]
    rcases mem_ordinaryGNSOfBound.mp hs with rfl | hnot
    · rfl
    · exact (hnot le_rfl).elim
  · rintro rfl
    exact ordinaryGNSOfBound_zero

/-- An additive submonoid `S` of `ι → ℕ` is an *ordinary GNS* if it is a generalized numerical
semigroup of the form `ordinaryGNSOfBound s` for some `s : ι → ℕ`. -/
@[expose]
def IsOrdinaryGNS (S : AddSubmonoid (ι → ℕ)) : Prop :=
  IsGeneralizedNumerical S ∧ ∃ s : ι → ℕ, S = ordinaryGNSOfBound s

/-- Definitional unfolding of `PaperLib.AddSubmonoid.IsOrdinaryGNS`. -/
theorem isOrdinaryGNS_def (S : AddSubmonoid (ι → ℕ)) :
    IsOrdinaryGNS S ↔ IsGeneralizedNumerical S ∧ ∃ s : ι → ℕ, S = ordinaryGNSOfBound s :=
  Iff.rfl

/-- Set-level characterization of `PaperLib.AddSubmonoid.IsOrdinaryGNS`. -/
theorem isOrdinaryGNS_iff_coe {S : AddSubmonoid (ι → ℕ)} :
    IsOrdinaryGNS S ↔
      IsGeneralizedNumerical S ∧ ∃ s : ι → ℕ, (S : Set (ι → ℕ)) = {0} ∪ (Set.Iic s)ᶜ := by
  simp only [isOrdinaryGNS_def, ← SetLike.coe_set_eq, coe_ordinaryGNSOfBound]

/-- The full submonoid `⊤ : AddSubmonoid (ι → ℕ)` is an ordinary GNS (with bound `0`). -/
@[simp]
theorem isOrdinaryGNS_top : IsOrdinaryGNS (⊤ : AddSubmonoid (ι → ℕ)) :=
  ⟨isGeneralizedNumerical_top, 0, ordinaryGNSOfBound_zero.symm⟩

section Finite

variable [Finite ι]

/-- Over `[Finite ι]`, `ordinaryGNSOfBound s` is a generalized numerical semigroup. -/
theorem isGeneralizedNumerical_ordinaryGNSOfBound (s : ι → ℕ) :
    IsGeneralizedNumerical (ordinaryGNSOfBound s) := by
  rw [isGeneralizedNumerical_def, ← gnsGaps_def, gnsGaps_ordinaryGNSOfBound]
  have hfin : (Set.Iic s).Finite := by
    rw [← gnsLowerBox_natCast]
    exact finite_gnsLowerBox _
  exact hfin.sdiff

/-- Over `[Finite ι]`, for every nonzero bound `s ≠ 0`, `ordinaryGNSOfBound s` is a Frobenius
GNS (with unique maximal gap `s`). -/
theorem isFrobeniusGNS_ordinaryGNSOfBound {s : ι → ℕ} (hs : s ≠ 0) :
    IsFrobeniusGNS (ordinaryGNSOfBound s) := by
  rw [isFrobeniusGNS_iff_isGreatest_gnsGaps (isGeneralizedNumerical_ordinaryGNSOfBound s),
    gnsGaps_ordinaryGNSOfBound]
  exact ⟨s, ⟨Set.mem_Iic.mpr le_rfl, hs⟩, fun _ hx ↦ Set.mem_Iic.mp hx.1⟩

/-- Over `[Finite ι]`, `ordinaryGNSOfBound s` is an ordinary GNS. -/
theorem isOrdinaryGNS_ordinaryGNSOfBound (s : ι → ℕ) :
    IsOrdinaryGNS (ordinaryGNSOfBound s) :=
  ⟨isGeneralizedNumerical_ordinaryGNSOfBound s, s, rfl⟩

end Finite

/-- Over `[Fintype ι]`, `ordinaryGNSOfBound s` has genus `(∏ i, (s i + 1)) - 1`. -/
theorem gnsGenus_ordinaryGNSOfBound [Fintype ι] (s : ι → ℕ) :
    gnsGenus (ordinaryGNSOfBound s) = (∏ i, (s i + 1)) - 1 := by
  rw [gnsGenus_def, gnsGaps_ordinaryGNSOfBound]
  have h0 : (0 : ι → ℕ) ∈ Set.Iic s := Set.mem_Iic.mpr (fun _ ↦ Nat.zero_le _)
  rw [Set.ncard_sdiff_singleton_of_mem h0, ncard_Iic_pi_nat]

end FrobeniusAndOrdinary

section AxisSlices

variable {ι : Type*} [DecidableEq ι]

/-- A subset `A : Set (ι → ℕ)` *lies in the coordinate axes* if every element of `A` has the form
`Pi.single i a` for some coordinate `i : ι` and `a : ℕ`. -/
@[expose]
def IsInGnsAxes (A : Set (ι → ℕ)) : Prop := ∀ h ∈ A, ∃ i a, h = Pi.single i a

/-- Definitional unfolding of `PaperLib.AddSubmonoid.IsInGnsAxes`. -/
theorem isInGnsAxes_def (A : Set (ι → ℕ)) :
    IsInGnsAxes A = (∀ h ∈ A, ∃ i a, h = Pi.single i a) := rfl

/-- Characterization of `PaperLib.AddSubmonoid.IsInGnsAxes`. -/
@[grind =]
theorem isInGnsAxes_iff {A : Set (ι → ℕ)} :
    IsInGnsAxes A ↔ ∀ h ∈ A, ∃ i a, h = Pi.single i a := Iff.rfl

/-- Over a nonempty subsingleton index type, all of `Set.univ : Set (ι → ℕ)` lies in the
coordinate axes. -/
theorem isInGnsAxes_univ_of_subsingleton [Subsingleton ι] [Nonempty ι] :
    IsInGnsAxes (Set.univ : Set (ι → ℕ)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h _
  refine ⟨i, h i, ?_⟩
  ext j
  cases Subsingleton.elim j i
  simp

/-- Over any subsingleton index type, the gap set `gnsGaps S` lies in the coordinate axes. -/
theorem isInGnsAxes_gnsGaps_of_subsingleton [Subsingleton ι] (S : AddSubmonoid (ι → ℕ)) :
    IsInGnsAxes (gnsGaps S) := by
  by_cases hne : Nonempty ι
  · exact fun h hh ↦ isInGnsAxes_univ_of_subsingleton h (Set.mem_univ h)
  · intro h hh
    have hzero : h = 0 := by
      ext j
      exact (hne ⟨j⟩).elim
    exact (zero_notMem_gnsGaps S (hzero ▸ hh)).elim

/-- The `i`-th *axis slice* `{n : ℕ | Pi.single i n ∈ S}` of `S : AddSubmonoid (ι → ℕ)`,
bundled as an `AddSubmonoid ℕ`. -/
@[expose]
def gnsAxisSlice (S : AddSubmonoid (ι → ℕ)) (i : ι) : AddSubmonoid ℕ where
  carrier := {n : ℕ | Pi.single i n ∈ S}
  zero_mem' := by simp [S.zero_mem]
  add_mem' {a b} ha hb := by
    change Pi.single i (a + b) ∈ S
    rw [Pi.single_add]
    exact S.add_mem ha hb

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsAxisSlice` on its carrier. -/
theorem gnsAxisSlice_def (S : AddSubmonoid (ι → ℕ)) (i : ι) :
    (gnsAxisSlice S i).carrier = {n : ℕ | Pi.single i n ∈ S} := rfl

/-- A natural number `n` belongs to `gnsAxisSlice S i` iff `Pi.single i n ∈ S`. -/
@[simp, grind =]
theorem mem_gnsAxisSlice {S : AddSubmonoid (ι → ℕ)} {i : ι} {n : ℕ} :
    n ∈ gnsAxisSlice S i ↔ Pi.single i n ∈ S := Iff.rfl

/-- `n` is a gap of the `i`-th axis slice `gnsAxisSlice S i` iff `Pi.single i n` is a gap of `S`.
-/
@[grind =]
theorem mem_numericalGaps_gnsAxisSlice {S : AddSubmonoid (ι → ℕ)} {i : ι} {n : ℕ} :
    n ∈ (gnsAxisSlice S i).numericalGaps ↔ Pi.single i n ∈ gnsGaps S := by
  rw [mem_numericalGaps, mem_gnsAxisSlice, mem_gnsGaps]

/-- Every coordinate-axis slice `gnsAxisSlice S i` of a generalized numerical semigroup `S` is a
one-dimensional numerical semigroup. -/
theorem IsGeneralizedNumerical.isNumericalSemigroup_gnsAxisSlice {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) (i : ι) : (gnsAxisSlice S i).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def]
  have hpre : ((gnsAxisSlice S i : Set ℕ)ᶜ) = Pi.single i ⁻¹' gnsGaps S := by
    ext n
    simp
  rw [hpre]
  exact hS.finite_gnsGaps.preimage (Pi.single_injective i).injOn

/-- If all gaps of a generalized numerical semigroup `S` over `[Fintype ι]` lie on the coordinate
axes, then `gnsGenus S` equals the sum of the genera of its coordinate-axis slices. -/
theorem gnsGenus_eq_sum_numericalGenus_gnsAxisSlice [Fintype ι] {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) (hax : IsInGnsAxes (gnsGaps S)) :
    gnsGenus S = ∑ i : ι, (gnsAxisSlice S i).numericalGenus := by
  let A : ι → Set (ι → ℕ) := fun i ↦ Pi.single i '' (gnsAxisSlice S i).numericalGaps
  have hA_sub : ∀ i, A i ⊆ gnsGaps S := by
    rintro i _ ⟨n, hn, rfl⟩
    exact mem_numericalGaps_gnsAxisSlice.mp hn
  have hA_fin : ∀ i, (A i).Finite := fun i ↦ hS.finite_gnsGaps.subset (hA_sub i)
  have hunion : gnsGaps S = ↑(Finset.univ.biUnion fun i ↦ (hA_fin i).toFinset) := by
    ext h
    rw [Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · intro hh
      obtain ⟨i, n, rfl⟩ := hax h hh
      exact ⟨i, Finset.mem_univ i,
        (hA_fin i).mem_toFinset.mpr ⟨n, mem_numericalGaps_gnsAxisSlice.mpr hh, rfl⟩⟩
    · rintro ⟨i, -, hh⟩
      exact hA_sub i ((hA_fin i).mem_toFinset.mp hh)
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun i ↦ (hA_fin i).toFinset := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro h hmem_i hmem_j
    obtain ⟨n, hn, rfl⟩ := (hA_fin i).mem_toFinset.mp hmem_i
    obtain ⟨m, -, heq⟩ := (hA_fin j).mem_toFinset.mp hmem_j
    have hn0 : n = 0 := by
      have hval := congr_fun heq i
      simpa [Pi.single_eq_of_ne hij] using hval.symm
    subst hn0
    have h0gap : (0 : ι → ℕ) ∈ gnsGaps S := by
      simpa using mem_numericalGaps_gnsAxisSlice.mp hn
    exact zero_notMem_gnsGaps S h0gap
  rw [gnsGenus_def, hunion, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, numericalGenus_def]
  exact Set.ncard_image_of_injective _ (Pi.single_injective i)

end AxisSlices

section Witnesses

private lemma mem_pair_unit_axes_iff (x : Fin 2 → ℕ) :
    x ∈ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℕ)) ↔ x 0 + x 1 = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl) <;> rfl
  · intro hsum
    rcases ( by omega : (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 1) ) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      ext j
      fin_cases j <;> assumption
    · right
      ext j
      fin_cases j <;> assumption

/-- The ordinary GNS `ordinaryGNSOfBound ![1, 1]` in `Fin 2 → ℕ` is an ordinary GNS. -/
theorem isOrdinaryGNS_ordinaryGNSOfBound_one_one :
    IsOrdinaryGNS (ordinaryGNSOfBound (![1, 1] : Fin 2 → ℕ)) :=
  isOrdinaryGNS_ordinaryGNSOfBound (![1, 1] : Fin 2 → ℕ)

/-- The ordinary GNS `ordinaryGNSOfBound ![1, 1]` in `Fin 2 → ℕ` is a Frobenius GNS. -/
theorem isFrobeniusGNS_ordinaryGNSOfBound_one_one :
    IsFrobeniusGNS (ordinaryGNSOfBound (![1, 1] : Fin 2 → ℕ)) := by
  refine isFrobeniusGNS_ordinaryGNSOfBound fun h ↦ ?_
  have h0 := congr_fun h 0
  simp at h0

/-- The ordinary GNS `ordinaryGNSOfBound ![1, 1]` in `Fin 2 → ℕ` has genus `3`
(gaps `![1, 0]`, `![0, 1]`, and `![1, 1]`). -/
theorem gnsGenus_ordinaryGNSOfBound_one_one :
    gnsGenus (ordinaryGNSOfBound (![1, 1] : Fin 2 → ℕ)) = 3 := by
  rw [gnsGenus_ordinaryGNSOfBound, Fin.prod_univ_two]
  simp

/-- Two-dimensional additive submonoid of `Fin 2 → ℕ` whose carrier is the complement
`({![1, 0], ![0, 1]} : Set (Fin 2 → ℕ))ᶜ` of the two unit coordinate vectors. -/
def gnsUnitAxesCompl : AddSubmonoid (Fin 2 → ℕ) where
  carrier := ({![1, 0], ![0, 1]} : Set (Fin 2 → ℕ))ᶜ
  zero_mem' := by
    rw [Set.mem_compl_iff, mem_pair_unit_axes_iff]
    decide
  add_mem' {a b} ha hb := by
    rw [Set.mem_compl_iff, mem_pair_unit_axes_iff] at ha hb ⊢
    simp only [Pi.add_apply]
    omega

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsUnitAxesCompl` on its carrier. -/
theorem gnsUnitAxesCompl_def :
    gnsUnitAxesCompl.carrier = ({![1, 0], ![0, 1]} : Set (Fin 2 → ℕ))ᶜ := by rfl

/-- Set coercion of `PaperLib.AddSubmonoid.gnsUnitAxesCompl`. -/
@[simp]
theorem coe_gnsUnitAxesCompl :
    (gnsUnitAxesCompl : Set (Fin 2 → ℕ)) = ({![1, 0], ![0, 1]} : Set (Fin 2 → ℕ))ᶜ := by rfl

/-- Membership in `gnsUnitAxesCompl` holds iff `x ≠ ![1, 0]` and `x ≠ ![0, 1]`. -/
@[simp, grind =]
theorem mem_gnsUnitAxesCompl {x : Fin 2 → ℕ} :
    x ∈ gnsUnitAxesCompl ↔ x ≠ ![1, 0] ∧ x ≠ ![0, 1] := by
  change x ∈ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℕ))ᶜ ↔ _
  simp [not_or]

/-- The gap set of `gnsUnitAxesCompl` is `{![1, 0], ![0, 1]}`. -/
@[simp]
theorem gnsGaps_gnsUnitAxesCompl :
    gnsGaps gnsUnitAxesCompl = {![1, 0], ![0, 1]} := by
  rw [gnsGaps_def, coe_gnsUnitAxesCompl, compl_compl]

/-- `gnsUnitAxesCompl` is a generalized numerical semigroup in `Fin 2 → ℕ`. -/
theorem isGeneralizedNumerical_gnsUnitAxesCompl :
    IsGeneralizedNumerical gnsUnitAxesCompl := by
  rw [isGeneralizedNumerical_def, ← gnsGaps_def, gnsGaps_gnsUnitAxesCompl]
  exact (Set.finite_singleton _).insert _

/-- `gnsUnitAxesCompl` has genus `2`. -/
theorem gnsGenus_gnsUnitAxesCompl : gnsGenus gnsUnitAxesCompl = 2 := by
  rw [gnsGenus_def, gnsGaps_gnsUnitAxesCompl, Set.ncard_pair]
  intro h
  have h0 := congr_fun h 0
  simp at h0

/-- `gnsUnitAxesCompl` is not a Frobenius GNS (its two gaps `![1, 0]` and `![0, 1]` are
incomparable maximal gaps). -/
theorem not_isFrobeniusGNS_gnsUnitAxesCompl : ¬ IsFrobeniusGNS gnsUnitAxesCompl := by
  rw [isFrobeniusGNS_iff_isGreatest_gnsGaps isGeneralizedNumerical_gnsUnitAxesCompl,
    gnsGaps_gnsUnitAxesCompl]
  rintro ⟨f, hf_mem, hf_ge⟩
  have h10 : (![1, 0] : Fin 2 → ℕ) ≤ f := hf_ge (by simp)
  have h01 : (![0, 1] : Fin 2 → ℕ) ≤ f := hf_ge (by simp)
  rcases hf_mem with rfl | rfl
  · have h := h01 1
    simp at h
  · have h := h10 0
    simp at h

/-- `gnsUnitAxesCompl` is not an ordinary GNS. -/
theorem not_isOrdinaryGNS_gnsUnitAxesCompl : ¬ IsOrdinaryGNS gnsUnitAxesCompl := by
  rintro ⟨-, s, hs⟩
  by_cases hs0 : s = 0
  · subst hs0
    rw [ordinaryGNSOfBound_zero] at hs
    have hg := gnsGenus_gnsUnitAxesCompl
    rw [hs, gnsGenus_top] at hg
    omega
  · exact not_isFrobeniusGNS_gnsUnitAxesCompl (hs ▸ isFrobeniusGNS_ordinaryGNSOfBound hs0)

/-- All gaps of `gnsUnitAxesCompl` lie in the coordinate axes of `Fin 2 → ℕ`. -/
theorem isInGnsAxes_gnsGaps_gnsUnitAxesCompl : IsInGnsAxes (gnsGaps gnsUnitAxesCompl) := by
  rw [gnsGaps_gnsUnitAxesCompl, isInGnsAxes_iff]
  rintro h (rfl | rfl)
  · refine ⟨0, 1, ?_⟩
    ext j
    fin_cases j <;> rfl
  · refine ⟨1, 1, ?_⟩
    ext j
    fin_cases j <;> rfl

/-- The submonoid `AddSubmonoid.closure {![1, 0]}` of `Fin 2 → ℕ` generated by a single
coordinate vector does not have finite complement, hence is not a generalized numerical
semigroup. -/
theorem not_isGeneralizedNumerical_closure_single_e0 :
    ¬ IsGeneralizedNumerical (closure ({![1, 0]} : Set (Fin 2 → ℕ))) := by
  intro hfin
  have hcoord : ∀ x ∈ closure ({![1, 0]} : Set (Fin 2 → ℕ)), x 1 = 0 := by
    intro x hx
    refine closure_induction ?_ rfl ?_ hx
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      rfl
    · intro a b _ _ ha hb
      simp [ha, hb]
  have hinj : Function.Injective (fun n : ℕ ↦ (![0, n + 1] : Fin 2 → ℕ)) := by
    intro m n hmn
    have h1 := congr_fun hmn 1
    simpa using h1
  have hsub :
      Set.range (fun n : ℕ ↦ (![0, n + 1] : Fin 2 → ℕ)) ⊆
        (closure ({![1, 0]} : Set (Fin 2 → ℕ)) : Set (Fin 2 → ℕ))ᶜ := by
    rintro _ ⟨n, rfl⟩ hmem
    have h1 := hcoord _ hmem
    simp at h1
  exact Set.infinite_range_of_injective hinj (hfin.subset hsub)

end Witnesses

end PaperLib.AddSubmonoid
