module

public import PaperLib.Order.Lattice.Trellis.TNorm
public import PaperLib.Order.Lattice.Trellis.SpecialElements
import PaperLib.Order.Lattice.Trellis.Subsets

/-!
# Interior Operators and Subtrellis T-Norm Extensions on Bounded Trellises

Theory of **interior operators** (`PaperLib.Order.InteriorOperator`) on meet-semitrellises, their
range meet-subtrellises and meet-sublattices, the **interior-operator extension theorem**
(`T^{I, V}` and the meet-distributive specialization `T^I`), and the **canonical finite-subtrellis
interior operator** `λ_A(x) = ⋁ (A ∩ ↓x)` together with its induced subtrellis t-norms
`T^{[A, V]}` and `T^{[A]}`.

## Main declarations

- **Interior operators & interior ranges**: `PaperLib.Order.InteriorOperator`,
  `PaperLib.Order.InteriorOperator.range`, `PaperLib.Order.IsInteriorRange`,
  `PaperLib.Order.InteriorOperator.apply_eq_self_of_mem_range`,
  `PaperLib.Order.InteriorOperator.mem_range_iff`, `PaperLib.Order.InteriorOperator.mono`,
  `PaperLib.Order.InteriorOperator.isMeetSubTrellis_range`,
  `PaperLib.Order.InteriorOperator.instMinRange`,
  `PaperLib.Order.InteriorOperator.instMeetSemiTrellisRange`,
  `PaperLib.Order.InteriorOperator.instBotRange`, `PaperLib.Order.InteriorOperator.instTopRange`,
  `PaperLib.Order.InteriorOperator.instBoundedPsosetRange`,
  `PaperLib.Order.InteriorOperator.isMeetSubLattice_range_of_subset_right_or_left`,
  `PaperLib.Order.InteriorOperator.isTrans_range_of_subset_right_or_left`.
- **Interior-operator extension theorem & meet-distributivity**:
  `PaperLib.Order.InteriorOperator.extend`, `PaperLib.Order.InteriorOperator.extend_apply`,
  `PaperLib.Order.InteriorOperator.extend_apply_details`,
  `PaperLib.Order.InteriorOperator.extendMeet`,
  `PaperLib.Order.InteriorOperator.extendMeet_apply`,
  `PaperLib.Order.InteriorOperator.extendMeet_apply_details`,
  `PaperLib.Order.InteriorOperator.extendMeet_inf_right`,
  `PaperLib.Order.InteriorOperator.extendMeet_inf_left`.
- **Canonical finite-subtrellis interior operator & subtrellis t-norms**:
  `PaperLib.Order.subtrellisLambda`, `PaperLib.Order.isLUB_subtrellisLambda`,
  `PaperLib.Order.subtrellisLambda_le_self`, `PaperLib.Order.le_subtrellisLambda_iff`,
  `PaperLib.Order.subtrellisLambda_eq_self_of_mem`, `PaperLib.Order.subtrellisLambda_mem`,
  `PaperLib.Order.subtrellisInterior`, `PaperLib.Order.range_subtrellisInterior`,
  `PaperLib.Order.BoundedPsoset.ofFiniteSubtrellisTop`,
  `PaperLib.Order.BoundedPsoset.ofFiniteSubtrellis`,
  `PaperLib.Order.TNorm.transportSubtrellisRange`,
  `PaperLib.Order.TNorm.transportSubtrellisRange_apply`,
  `PaperLib.Order.TNorm.ofSubtrellisWith`, `PaperLib.Order.TNorm.ofSubtrellisWith_apply`,
  `PaperLib.Order.TNorm.ofSubtrellisWith_apply_details`, `PaperLib.Order.TNorm.ofSubtrellis`,
  `PaperLib.Order.TNorm.ofSubtrellis_apply`, `PaperLib.Order.TNorm.ofSubtrellis_apply_details`.

## References

- C. J. Everett, *Closure Operators and Galois Theory in Lattices*, Transactions of the American
  Mathematical Society 55 (1944), 514–525, `doi:10.1090/s0002-9947-1944-0010556-9`.
- Helen L. Skala, *Trellis theory*, Memoirs of the American Mathematical Society 121 (1972),
  `doi:10.1090/memo/0121`.
- Erich Peter Klement, Radko Mesiar, and Endre Pap, *Triangular Norms*, Trends in Logic 8, Kluwer
  Academic Publishers, Dordrecht, 2000, `doi:10.1007/978-94-015-9540-7`.
- Funda Karaçal and Radko Mesiar, *Uninorms on bounded lattices*, Fuzzy Sets and Systems (2014),
  `doi:10.1016/j.fss.2014.05.001`.
- Yao Ouyang, Hua-Peng Zhang, and Bernard De Baets, *Constructing uninorms via closure operators
  on a bounded lattice*, Fuzzy Sets and Systems (2019), `doi:10.1016/j.fss.2019.05.006`.
-/

public section

namespace PaperLib.Order

/-! ### 1. Interior Operators on Meet-Semitrellises -/

/-- An **interior operator** on a meet-semitrellis `α`: a contractive, idempotent, meet-preserving
self-map `I : α → α`. -/
@[ext]
structure InteriorOperator (α : Type*) [LE α] [LT α] [Min α] [MeetSemiTrellis α] where
  /-- Underlying map of the interior operator. -/
  toFun : α → α
  /-- Contractivity `I x ≤ x`. -/
  protected le_self' : ∀ x : α, toFun x ≤ x
  /-- Idempotence `I (I x) = I x`. -/
  protected idem' : ∀ x : α, toFun (toFun x) = toFun x
  /-- Meet-preservation `I (x ⊓ y) = I x ⊓ I y`. -/
  protected map_inf' : ∀ x y : α, toFun (x ⊓ y) = toFun x ⊓ toFun y

namespace InteriorOperator

section MeetSemiTrellis
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] (I : InteriorOperator α)

/-- Coercion of an `InteriorOperator α` to a function `α → α`. -/
instance instCoeFun : CoeFun (InteriorOperator α) (fun _ ↦ α → α) :=
  ⟨InteriorOperator.toFun⟩

@[simp] lemma coe_mk (f : α → α) (hle hidem hinf) :
    (⟨f, hle, hidem, hinf⟩ : InteriorOperator α) = f := rfl

/-- Contractivity `I x ≤ x` of an interior operator. -/
theorem le_self (x : α) : I x ≤ x := I.le_self' x

/-- Idempotence `I (I x) = I x` of an interior operator. -/
@[simp] theorem idem (x : α) : I (I x) = I x := I.idem' x

/-- Meet-preservation `I (x ⊓ y) = I x ⊓ I y` of an interior operator. -/
@[simp] theorem map_inf (x y : α) : I (x ⊓ y) = I x ⊓ I y := I.map_inf' x y

/-- The **interior range** `R_I = Set.range I` of an interior operator `I`. -/
@[expose] def range : Set α := Set.range I

lemma range_def : I.range = Set.range I := rfl

lemma apply_mem_range (x : α) : I x ∈ I.range := ⟨x, rfl⟩

/-- Every element in the range of `I` is a fixed point of `I`. -/
theorem apply_eq_self_of_mem_range {x : α} (hx : x ∈ I.range) : I x = x := by
  rcases hx with ⟨u, rfl⟩; exact I.idem u

/-- An element `x` belongs to `I.range` if and only if `I x = x`. -/
@[simp] theorem mem_range_iff {x : α} : x ∈ I.range ↔ I x = x :=
  ⟨I.apply_eq_self_of_mem_range, fun hx ↦ ⟨x, hx⟩⟩

/-- Every interior operator on a meet-semitrellis is monotone (`x ≤ y → I x ≤ I y`). -/
theorem mono {x y : α} (hxy : x ≤ y) : I x ≤ I y := by
  rw [MeetSemiTrellis.le_iff_inf_eq_left, ← I.map_inf, MeetSemiTrellis.inf_eq_left_iff.mpr hxy]

/-- The range `I.range` of an interior operator is a meet-subtrellis of `α`. -/
theorem isMeetSubTrellis_range : IsMeetSubTrellis I.range := fun a b ha hb ↦ by
  rw [I.mem_range_iff, I.map_inf, I.apply_eq_self_of_mem_range ha, I.apply_eq_self_of_mem_range hb]

/-- Induced `Min` operation on `I.range`. -/
instance instMinRange : Min I.range :=
  MeetSemiTrellis.subtypeMin I.isMeetSubTrellis_range

/-- Induced `MeetSemiTrellis` instance on `I.range`. -/
instance instMeetSemiTrellisRange : MeetSemiTrellis I.range :=
  MeetSemiTrellis.subtype I.isMeetSubTrellis_range

@[simp] lemma coe_inf_range (a b : I.range) : ((a ⊓ b : I.range) : α) = (a : α) ⊓ (b : α) := rfl

/-- If `I.range` lies in `rightTransitiveSet α` or `leftTransitiveSet α`, then `I.range` is a
meet-sublattice of `α`. -/
theorem isMeetSubLattice_range_of_subset_right_or_left
    (h : I.range ⊆ Psoset.rightTransitiveSet α ∨ I.range ⊆ Psoset.leftTransitiveSet α) :
    IsMeetSubLattice I.range :=
  I.isMeetSubTrellis_range.isMeetSubLattice_of_subset_right_or_left h

/-- Induced `IsTrans` on `I.range` when `I.range ⊆ rightTransitiveSet α` or
`I.range ⊆ leftTransitiveSet α`. -/
theorem isTrans_range_of_subset_right_or_left
    (h : I.range ⊆ Psoset.rightTransitiveSet α ∨ I.range ⊆ Psoset.leftTransitiveSet α) :
    IsTrans I.range (· ≤ ·) :=
  ⟨fun a b c hab hbc ↦ (I.isMeetSubLattice_range_of_subset_right_or_left h).2 a.2 b.2 c.2 hab hbc⟩
end MeetSemiTrellis

section Top
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] [Top α] (I : InteriorOperator α)

/-- `I ⊤` belongs to `I.range`. -/
theorem top_range_mem : I ⊤ ∈ I.range := ⟨⊤, rfl⟩

/-- Induced `Top` element on `I.range`. -/
instance instTopRange : Top I.range := ⟨⟨I ⊤, I.top_range_mem⟩⟩

@[simp] lemma coe_top_range : ((⊤ : I.range) : α) = I ⊤ := rfl
end Top

section Bounded
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] [Bot α] [Top α] [BoundedPsoset α]
  (I : InteriorOperator α)

@[simp] theorem map_bot : I ⊥ = ⊥ := BoundedPsoset.le_bot_iff.mp (I.le_self ⊥)

/-- `⊥` belongs to the range of every interior operator on a bounded meet-semitrellis. -/
theorem bot_mem_range : (⊥ : α) ∈ I.range := ⟨⊥, I.map_bot⟩

/-- `I ⊤` is the greatest element of `I.range`. -/
theorem le_map_top_of_mem_range {x : α} (hx : x ∈ I.range) : x ≤ I ⊤ := by
  rcases hx with ⟨u, rfl⟩; exact I.mono (BoundedPsoset.le_top u)

/-- Induced `Bot` element on `I.range`. -/
instance instBotRange : Bot I.range := BoundedPsoset.subtypeBot I.bot_mem_range

/-- Induced `BoundedPsoset` structure on `I.range` with bottom `⊥` and top `I ⊤`. -/
instance instBoundedPsosetRange : BoundedPsoset I.range where
  bot_le a := BoundedPsoset.bot_le a.1
  le_top a := I.le_map_top_of_mem_range a.2

@[simp] lemma coe_bot_range : ((⊥ : I.range) : α) = ⊥ := rfl
end Bounded
end InteriorOperator

/-- A subset `R : Set α` is an **interior range** if `R = I.range` for some interior operator `I`
on `α`. -/
@[expose] def IsInteriorRange {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α]
    (R : Set α) : Prop :=
  ∃ I : InteriorOperator α, I.range = R

lemma isInteriorRange_iff {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] (R : Set α) :
    IsInteriorRange R ↔ ∃ I : InteriorOperator α, I.range = R := Iff.rfl

/-! ### 2. Interior-Operator Extension Theorem and Meet-Preserving Corollary -/

namespace InteriorOperator
section Extension
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] [Bot α] [Top α] [BoundedPsoset α]
  (I : InteriorOperator α) (hrtr : I.range ⊆ Psoset.rightTransitiveSet α)

private lemma coe_V_ne_top (V : TNorm I.range) {x y : α} (hx : x ≠ ⊤) :
    ((V ⟨I x, I.apply_mem_range x⟩ ⟨I y, I.apply_mem_range y⟩ : I.range) : α) ≠ ⊤ := by
  intro htop
  have hle1 : ((V ⟨I x, I.apply_mem_range x⟩ ⟨I y, I.apply_mem_range y⟩ : I.range) : α) ≤ I x :=
    V.le_left ⟨I x, I.apply_mem_range x⟩ ⟨I y, I.apply_mem_range y⟩
  exact hx (BoundedPsoset.top_le_iff.mp
    ((BoundedPsoset.top_le_iff.mp (htop ▸ hle1)) ▸ I.le_self x))

/-- **Interior-operator extension theorem**: given an interior operator `I` on a bounded
meet-semitrellis `α` with `I.range ⊆ Psoset.rightTransitiveSet α` and any t-norm `V` on `I.range`,
the operation `T^{I, V}` (`y` if `x = ⊤`, `x` if `y = ⊤`, and `V (I x) (I y)` otherwise) is a
t-norm on `α`. -/
noncomputable def extend (V : TNorm I.range) : TNorm α where
  toFun x y := by
    classical
    exact if x = ⊤ then y else if y = ⊤ then x else
      (V ⟨I x, I.apply_mem_range x⟩ ⟨I y, I.apply_mem_range y⟩ : α)
  mono' := by
    classical
    intro x₁ x₂ y₁ y₂ hx hy
    by_cases hx₁ : x₁ = ⊤
    · simp [hx₁, BoundedPsoset.top_le_iff.mp (hx₁ ▸ hx), hy]
    · by_cases hy₁ : y₁ = ⊤
      · have hy₂ : y₂ = ⊤ := BoundedPsoset.top_le_iff.mp (hy₁ ▸ hy)
        by_cases hx₂ : x₂ = ⊤ <;> simp [hx₁, hy₁, hx₂, hy₂, hx, BoundedPsoset.le_top]
      · set w : I.range := V ⟨I x₁, I.apply_mem_range x₁⟩ ⟨I y₁, I.apply_mem_range y₁⟩
        have hw_rtr : Psoset.IsRightTransitive (w : α) := hrtr w.2
        by_cases hx₂ : x₂ = ⊤
        · by_cases hy₂ : y₂ = ⊤
          · simp [hx₁, hy₁, hx₂, hy₂, BoundedPsoset.le_top]
          · simp only [hx₁, hy₁, hx₂, ↓reduceIte]
            exact hw_rtr (hw_rtr (V.le_right _ _) (I.le_self y₁)) hy
        · by_cases hy₂ : y₂ = ⊤
          · simp only [hx₁, hy₁, hx₂, hy₂, ↓reduceIte]
            exact hw_rtr (hw_rtr (V.le_left _ _) (I.le_self x₁)) hx
          · simp only [hx₁, hy₁, hx₂, hy₂, ↓reduceIte]; exact V.mono (I.mono hx) (I.mono hy)
  comm' x y := by
    classical
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp only [hx, hy, ↓reduceIte]; exact congrArg Subtype.val (V.comm _ _)
  assoc' x y z := by
    classical
    by_cases hx : x = ⊤
    · subst hx; simp
    by_cases hy : y = ⊤
    · subst hy; by_cases hz : z = ⊤ <;> simp [hx, hz]
    by_cases hz : z = ⊤
    · subst hz; simp [hx, hy]
    have hxy_ne :
        ((V ⟨I x, I.apply_mem_range x⟩ ⟨I y, I.apply_mem_range y⟩ : I.range) : α) ≠ ⊤ :=
      I.coe_V_ne_top V hx
    have hyz_ne :
        ((V ⟨I y, I.apply_mem_range y⟩ ⟨I z, I.apply_mem_range z⟩ : I.range) : α) ≠ ⊤ :=
      I.coe_V_ne_top V hy
    simp only [hx, hy, hz, hxy_ne, hyz_ne, ↓reduceIte]
    have h1 : (⟨I (V ⟨I x, I.apply_mem_range x⟩ ⟨I y, I.apply_mem_range y⟩ : α),
        I.apply_mem_range _⟩ : I.range) =
        V ⟨I x, I.apply_mem_range x⟩ ⟨I y, I.apply_mem_range y⟩ :=
      Subtype.ext (I.apply_eq_self_of_mem_range (V _ _).2)
    have h2 : (⟨I (V ⟨I y, I.apply_mem_range y⟩ ⟨I z, I.apply_mem_range z⟩ : α),
        I.apply_mem_range _⟩ : I.range) =
        V ⟨I y, I.apply_mem_range y⟩ ⟨I z, I.apply_mem_range z⟩ :=
      Subtype.ext (I.apply_eq_self_of_mem_range (V _ _).2)
    rw [h1, h2]; exact congrArg Subtype.val (V.assoc _ _ _)
  map_top_right' x := by classical by_cases hx : x = ⊤ <;> simp [hx]

/-- Defining piecewise formula for `I.extend hrtr V`. -/
theorem extend_apply (V : TNorm I.range) (x y : α) :
    I.extend hrtr V x y = (by
      classical
      exact if x = ⊤ then y else if y = ⊤ then x else
        (V ⟨I x, I.apply_mem_range x⟩ ⟨I y, I.apply_mem_range y⟩ : α)) := by rfl

/-- Four-branch piecewise formula for `I.extend hrtr V` distinguishing `x, y ∈ I.range`. -/
theorem extend_apply_details (V : TNorm I.range) (x y : α) :
    I.extend hrtr V x y = (by
      classical
      exact if x = ⊤ then y else if y = ⊤ then x else
        if h : x ∈ I.range ∧ y ∈ I.range then (V ⟨x, h.1⟩ ⟨y, h.2⟩ : α)
        else (V ⟨I x, I.apply_mem_range x⟩ ⟨I y, I.apply_mem_range y⟩ : α)) := by
  classical
  rw [I.extend_apply hrtr V x y]
  by_cases hx : x = ⊤
  · simp [hx]
  by_cases hy : y = ⊤
  · simp [hx, hy]
  simp only [hx, hy, ↓reduceIte]; split_ifs with hmem
  · congr 2
    · exact Subtype.ext (I.apply_eq_self_of_mem_range hmem.1)
    · exact Subtype.ext (I.apply_eq_self_of_mem_range hmem.2)
  · rfl

/-- **Meet-preserving extension** `T^I = T^{I, ⊓}` of the restricted meet t-norm on `I.range`. -/
noncomputable def extendMeet : TNorm α :=
  let _ : IsTrans I.range (· ≤ ·) := I.isTrans_range_of_subset_right_or_left (Or.inl hrtr)
  I.extend hrtr TNorm.infOfIsTrans

/-- Piecewise formula for `I.extendMeet hrtr`: `y` if `x = ⊤`, `x` if `y = ⊤`, and `I (x ⊓ y)`
otherwise. -/
theorem extendMeet_apply (x y : α) :
    I.extendMeet hrtr x y =
      (by classical exact if x = ⊤ then y else if y = ⊤ then x else I (x ⊓ y)) := by
  classical
  let _ : IsTrans I.range (· ≤ ·) := I.isTrans_range_of_subset_right_or_left (Or.inl hrtr)
  change I.extend hrtr TNorm.infOfIsTrans x y = _
  rw [I.extend_apply]
  by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [hx, hy, I.map_inf]

/-- Detailed four-branch formula for `I.extendMeet hrtr`: `y` if `x = ⊤`, `x` if `y = ⊤`, `x ⊓ y`
if `x, y ∈ I.range \ {⊤}`, and `I (x ⊓ y)` otherwise. -/
theorem extendMeet_apply_details (x y : α) :
    I.extendMeet hrtr x y = (by
      classical
      exact if x = ⊤ then y else if y = ⊤ then x else
        if x ∈ I.range ∧ y ∈ I.range then x ⊓ y else I (x ⊓ y)) := by
  classical
  rw [I.extendMeet_apply hrtr x y]
  by_cases hx : x = ⊤
  · simp [hx]
  by_cases hy : y = ⊤
  · simp [hx, hy]
  simp only [hx, hy, ↓reduceIte]; split_ifs with hmem
  · rw [I.map_inf, I.apply_eq_self_of_mem_range hmem.1, I.apply_eq_self_of_mem_range hmem.2]
  · rfl

/-- Right meet-distributivity of `I.extendMeet hrtr`:
`I.extendMeet hrtr x (y ⊓ z) = I.extendMeet hrtr x y ⊓ I.extendMeet hrtr x z`. -/
theorem extendMeet_inf_right (x y z : α) :
    I.extendMeet hrtr x (y ⊓ z) = I.extendMeet hrtr x y ⊓ I.extendMeet hrtr x z := by
  classical
  by_cases hx : x = ⊤
  · subst hx; simp [I.extendMeet_apply]
  by_cases hy : y = ⊤
  · subst hy
    by_cases hz : z = ⊤
    · subst hz; simp [I.extendMeet_apply, hx]
    · rw [BoundedPsoset.top_inf_eq, I.extendMeet_apply hrtr x ⊤, I.extendMeet_apply hrtr x z]
      simp only [hx, hz, ↓reduceIte]
      have hle : I (x ⊓ z) ≤ x :=
        (hrtr (I.apply_mem_range _)) (I.mono (MeetSemiTrellis.inf_le_left x z)) (I.le_self x)
      exact (MeetSemiTrellis.inf_eq_right_iff.mpr hle).symm
  · by_cases hz : z = ⊤
    · subst hz
      rw [BoundedPsoset.inf_top_eq, I.extendMeet_apply hrtr x ⊤, I.extendMeet_apply hrtr x y]
      simp only [hx, hy, ↓reduceIte]
      have hle : I (x ⊓ y) ≤ x :=
        (hrtr (I.apply_mem_range _)) (I.mono (MeetSemiTrellis.inf_le_left x y)) (I.le_self x)
      exact (MeetSemiTrellis.inf_eq_left_iff.mpr hle).symm
    · have hyz : y ⊓ z ≠ ⊤ := fun h ↦
        hy (BoundedPsoset.top_le_iff.mp (h ▸ MeetSemiTrellis.inf_le_left y z))
      rw [I.extendMeet_apply hrtr x (y ⊓ z), I.extendMeet_apply hrtr x y,
        I.extendMeet_apply hrtr x z]
      simp only [hx, hy, hz, hyz, ↓reduceIte, I.map_inf]
      let _ : IsTrans I.range (· ≤ ·) := I.isTrans_range_of_subset_right_or_left (Or.inl hrtr)
      let a : I.range := ⟨I x, I.apply_mem_range x⟩
      let b : I.range := ⟨I y, I.apply_mem_range y⟩
      let c : I.range := ⟨I z, I.apply_mem_range z⟩
      have heq : (TNorm.infOfIsTrans a (TNorm.infOfIsTrans b c) : I.range) =
          TNorm.infOfIsTrans (TNorm.infOfIsTrans a b) (TNorm.infOfIsTrans a c) := calc
        TNorm.infOfIsTrans a (TNorm.infOfIsTrans b c)
          = TNorm.infOfIsTrans (TNorm.infOfIsTrans a a) (TNorm.infOfIsTrans b c) := by
            rw [TNorm.infOfIsTrans_apply a a, MeetSemiTrellis.inf_idem]
        _ = TNorm.infOfIsTrans a (TNorm.infOfIsTrans a (TNorm.infOfIsTrans b c)) :=
            ((TNorm.infOfIsTrans (α := I.range)).assoc a a _).symm
        _ = TNorm.infOfIsTrans a (TNorm.infOfIsTrans (TNorm.infOfIsTrans a b) c) := by
            rw [(TNorm.infOfIsTrans (α := I.range)).assoc a b c]
        _ = TNorm.infOfIsTrans a (TNorm.infOfIsTrans c (TNorm.infOfIsTrans a b)) := by
            rw [(TNorm.infOfIsTrans (α := I.range)).comm _ c]
        _ = TNorm.infOfIsTrans (TNorm.infOfIsTrans a c) (TNorm.infOfIsTrans a b) :=
            (TNorm.infOfIsTrans (α := I.range)).assoc a c _
        _ = TNorm.infOfIsTrans (TNorm.infOfIsTrans a b) (TNorm.infOfIsTrans a c) :=
            (TNorm.infOfIsTrans (α := I.range)).comm _ _
      exact congrArg Subtype.val heq

/-- Left meet-distributivity of `I.extendMeet hrtr`:
`I.extendMeet hrtr (x ⊓ y) z = I.extendMeet hrtr x z ⊓ I.extendMeet hrtr y z`. -/
theorem extendMeet_inf_left (x y z : α) :
    I.extendMeet hrtr (x ⊓ y) z = I.extendMeet hrtr x z ⊓ I.extendMeet hrtr y z := by
  rw [(I.extendMeet hrtr).comm (x ⊓ y) z, (I.extendMeet hrtr).comm x z,
    (I.extendMeet hrtr).comm y z]
  exact I.extendMeet_inf_right hrtr z x y

end Extension
end InteriorOperator

/-! ### 3. Canonical Finite-Subtrellis Interior Operator `λ_A` and Subtrellis T-Norms -/

lemma nonempty_toFinset_inter_downset {α : Type*} [LE α] [Bot α] [Top α] [BoundedPsoset α]
    {A : Set α} (hfin : A.Finite) (hbot : (⊥ : α) ∈ A) (x : α) :
    (hfin.inter_of_left (Psoset.downset x)).toFinset.Nonempty :=
  ⟨⊥, (Set.Finite.mem_toFinset _).mpr ⟨hbot, BoundedPsoset.bot_le x⟩⟩

lemma subset_rtr_toFinset_inter_downset {β : Type*} [LE β] {A : Set β} (hfin : A.Finite)
    (hrtr : A ⊆ Psoset.rightTransitiveSet β) (x : β) :
    ((hfin.inter_of_left (Psoset.downset x)).toFinset : Set β) ⊆ Psoset.rightTransitiveSet β := by
  rw [Set.Finite.coe_toFinset]; exact fun _ ha ↦ hrtr ha.1

section SubtrellisLambda
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] [Bot α] [Top α] [BoundedPsoset α]

/-- Canonical map `λ_A(x) = ⋁ (A ∩ ↓x)` associated with a finite subset `A ⊆ X^{\mathrm{rtr}}`
containing `⊥` in a bounded trellis `α`. -/
noncomputable def subtrellisLambda (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (x : α) : α :=
  PaperLib.Finset.trellisSup ((hfin.inter_of_left (Psoset.downset x)).toFinset)
    (nonempty_toFinset_inter_downset hfin hbot x) (subset_rtr_toFinset_inter_downset hfin hrtr x)

/-- `subtrellisLambda A hfin hbot hrtr x` is the least upper bound of `A ∩ Psoset.downset x`. -/
theorem isLUB_subtrellisLambda (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (x : α) :
    Psoset.IsLUB (A ∩ Psoset.downset x) (subtrellisLambda A hfin hbot hrtr x) := by
  have h := PaperLib.Finset.isLUB_trellisSup ((hfin.inter_of_left (Psoset.downset x)).toFinset)
    (nonempty_toFinset_inter_downset hfin hbot x) (subset_rtr_toFinset_inter_downset hfin hrtr x)
  rwa [Set.Finite.coe_toFinset] at h

/-- Contractivity `λ_A(x) ≤ x` of `subtrellisLambda`. -/
theorem subtrellisLambda_le_self (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (x : α) :
    subtrellisLambda A hfin hbot hrtr x ≤ x :=
  (isLUB_subtrellisLambda A hfin hbot hrtr x).2 x fun _ ha ↦ ha.2

/-- Upper-bound universal property:
`subtrellisLambda A hfin hbot hrtr x ≤ y ↔ ∀ a ∈ A, a ≤ x → a ≤ y`. -/
theorem subtrellisLambda_le_iff (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) {x y : α} :
    subtrellisLambda A hfin hbot hrtr x ≤ y ↔ ∀ a ∈ A, a ≤ x → a ≤ y := by
  rw [subtrellisLambda, PaperLib.Finset.trellisSup_le_iff]
  simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Psoset.mem_downset, and_imp]

/-- For `a ∈ A`, `a ≤ subtrellisLambda A hfin hbot hrtr x` holds if and only if `a ≤ x`. -/
theorem le_subtrellisLambda_iff (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) {a x : α} (ha : a ∈ A) :
    a ≤ subtrellisLambda A hfin hbot hrtr x ↔ a ≤ x :=
  ⟨fun h ↦ (hrtr ha) h (subtrellisLambda_le_self A hfin hbot hrtr x),
   fun h ↦ (isLUB_subtrellisLambda A hfin hbot hrtr x).1 a ⟨ha, h⟩⟩

/-- Every element `a ∈ A` is fixed by `subtrellisLambda A hfin hbot hrtr`. -/
theorem subtrellisLambda_eq_self_of_mem (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) {a : α} (ha : a ∈ A) :
    subtrellisLambda A hfin hbot hrtr a = a :=
  Psoset.le_antisymm _ _ (subtrellisLambda_le_self A hfin hbot hrtr a)
    ((le_subtrellisLambda_iff A hfin hbot hrtr ha).mpr (Psoset.le_refl a))

@[simp] theorem subtrellisLambda_bot (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) :
    subtrellisLambda A hfin hbot hrtr ⊥ = ⊥ :=
  BoundedPsoset.le_bot_iff.mp (subtrellisLambda_le_self A hfin hbot hrtr ⊥)

/-- When `A` is a join-subtrellis, `subtrellisLambda A hfin hbot hrtr x ∈ A` for every `x : α`. -/
theorem subtrellisLambda_mem {A : Set α} (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hjoin : IsJoinSubTrellis A) (x : α) :
    subtrellisLambda A hfin hbot hrtr x ∈ A := by
  refine PaperLib.Finset.trellisSup_mem_of_isJoinSubTrellis
    (nonempty_toFinset_inter_downset hfin hbot x)
    (subset_rtr_toFinset_inter_downset hfin hrtr x) hjoin ?_
  rw [Set.Finite.coe_toFinset]; exact Set.inter_subset_left

/-- **Canonical finite-subtrellis interior operator**: for any finite subtrellis
`A ⊆ Psoset.rightTransitiveSet α` containing `⊥`, `subtrellisLambda A` is an interior operator on
`α`. -/
noncomputable def subtrellisInterior (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A) : InteriorOperator α where
  toFun := subtrellisLambda A hfin hbot hrtr
  le_self' := subtrellisLambda_le_self A hfin hbot hrtr
  idem' x := subtrellisLambda_eq_self_of_mem A hfin hbot hrtr
    (subtrellisLambda_mem hfin hbot hrtr hsub.2 x)
  map_inf' x y := by
    apply Psoset.le_antisymm
    · rw [subtrellisLambda_le_iff]
      intro a ha hax_y
      exact MeetSemiTrellis.le_inf a _ _
        ((le_subtrellisLambda_iff A hfin hbot hrtr ha).mpr
          (hrtr ha hax_y (MeetSemiTrellis.inf_le_left x y)))
        ((le_subtrellisLambda_iff A hfin hbot hrtr ha).mpr
          (hrtr ha hax_y (MeetSemiTrellis.inf_le_right x y)))
    · set c := subtrellisLambda A hfin hbot hrtr x ⊓ subtrellisLambda A hfin hbot hrtr y
      have hcA : c ∈ A := hsub.1 (subtrellisLambda_mem hfin hbot hrtr hsub.2 x)
        (subtrellisLambda_mem hfin hbot hrtr hsub.2 y)
      exact (le_subtrellisLambda_iff A hfin hbot hrtr hcA).mpr (MeetSemiTrellis.le_inf c x y
        ((hrtr hcA) (MeetSemiTrellis.inf_le_left _ _) (subtrellisLambda_le_self A hfin hbot hrtr x))
        ((hrtr hcA) (MeetSemiTrellis.inf_le_right _ _)
          (subtrellisLambda_le_self A hfin hbot hrtr y)))

@[simp] lemma subtrellisInterior_apply (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A) (x : α) :
    subtrellisInterior A hfin hbot hrtr hsub x = subtrellisLambda A hfin hbot hrtr x := by rfl

/-- The interior range of `subtrellisInterior A hfin hbot hrtr hsub` equals `A`. -/
@[simp] theorem range_subtrellisInterior (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A) :
    (subtrellisInterior A hfin hbot hrtr hsub).range = A := by
  ext x
  exact ⟨by rintro ⟨u, rfl⟩; exact subtrellisLambda_mem hfin hbot hrtr hsub.2 u,
    fun hx ↦ ⟨x, subtrellisLambda_eq_self_of_mem A hfin hbot hrtr hx⟩⟩

/-- Induced `Top` element `λ_A(⊤) = ⋁ A` on a finite subtrellis
`A ⊆ Psoset.rightTransitiveSet α` containing `⊥`. -/
@[expose, instance_reducible]
noncomputable def BoundedPsoset.ofFiniteSubtrellisTop {A : Set α} (hfin : A.Finite)
    (hbot : (⊥ : α) ∈ A) (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A) :
    Top A :=
  ⟨⟨subtrellisLambda A hfin hbot hrtr ⊤, subtrellisLambda_mem hfin hbot hrtr hsub.2 ⊤⟩⟩

/-- Induced `BoundedPsoset` structure on a finite subtrellis `A ⊆ Psoset.rightTransitiveSet α`
containing `⊥`, with bottom `⊥` and top `λ_A(⊤) = ⋁ A`. -/
theorem BoundedPsoset.ofFiniteSubtrellis {A : Set α} (hfin : A.Finite)
    (hbot : (⊥ : α) ∈ A) (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A) :
    @BoundedPsoset A _ (BoundedPsoset.subtypeBot hbot)
      (BoundedPsoset.ofFiniteSubtrellisTop hfin hbot hrtr hsub) :=
  let _ : Bot A := BoundedPsoset.subtypeBot hbot
  let _ : Top A := BoundedPsoset.ofFiniteSubtrellisTop hfin hbot hrtr hsub
  { bot_le := fun a ↦ BoundedPsoset.bot_le a.1
    le_top := fun a ↦
      (le_subtrellisLambda_iff A hfin hbot hrtr a.2).mpr (BoundedPsoset.le_top a.1) }

namespace TNorm

/-- Transport a t-norm on `(A, ≤, ⊥, λ_A(⊤))` along `(subtrellisInterior A ...).range = A`. -/
noncomputable def transportSubtrellisRange {A : Set α} (hfin : A.Finite)
    (hbot : (⊥ : α) ∈ A) (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A)
    (V : @TNorm A _ _ (instPsosetSubtype (· ∈ A)) (BoundedPsoset.subtypeBot hbot)
      (BoundedPsoset.ofFiniteSubtrellisTop hfin hbot hrtr hsub)
      (BoundedPsoset.ofFiniteSubtrellis hfin hbot hrtr hsub)) :
    TNorm (subtrellisInterior A hfin hbot hrtr hsub).range := by
  let I := subtrellisInterior A hfin hbot hrtr hsub
  let _ : Psoset A := instPsosetSubtype (· ∈ A)
  let _ : Bot A := BoundedPsoset.subtypeBot hbot
  let _ : Top A := BoundedPsoset.ofFiniteSubtrellisTop hfin hbot hrtr hsub
  let _ : BoundedPsoset A := BoundedPsoset.ofFiniteSubtrellis hfin hbot hrtr hsub
  have hmemA : ∀ u : I.range, u.1 ∈ A := fun u ↦
    (range_subtrellisInterior A hfin hbot hrtr hsub) ▸ u.2
  have hmemR : ∀ u : A, u.1 ∈ I.range := fun u ↦
    (range_subtrellisInterior A hfin hbot hrtr hsub).symm ▸ u.2
  let f : I.range → I.range → I.range := fun u v ↦
    ⟨(V ⟨u.1, hmemA u⟩ ⟨v.1, hmemA v⟩ : A).1, hmemR (V ⟨u.1, hmemA u⟩ ⟨v.1, hmemA v⟩)⟩
  refine
    { toFun := f
      mono' := fun {u₁ u₂ v₁ v₂} hu hv ↦ V.mono hu hv
      comm' := fun u v ↦ Subtype.ext ?_
      assoc' := fun u v w ↦ Subtype.ext ?_
      map_top_right' := fun u ↦ Subtype.ext ?_ }
  · change (V ⟨u.1, hmemA u⟩ ⟨v.1, hmemA v⟩ : A).1 = (V ⟨v.1, hmemA v⟩ ⟨u.1, hmemA u⟩ : A).1
    exact congrArg Subtype.val (V.comm ⟨u.1, hmemA u⟩ ⟨v.1, hmemA v⟩)
  · have hvw : (⟨(f v w).1, hmemA (f v w)⟩ : A) = V ⟨v.1, hmemA v⟩ ⟨w.1, hmemA w⟩ := rfl
    have huv : (⟨(f u v).1, hmemA (f u v)⟩ : A) = V ⟨u.1, hmemA u⟩ ⟨v.1, hmemA v⟩ := rfl
    change (V ⟨u.1, hmemA u⟩ ⟨(f v w).1, hmemA (f v w)⟩ : A).1 =
      (V ⟨(f u v).1, hmemA (f u v)⟩ ⟨w.1, hmemA w⟩ : A).1
    rw [hvw, huv]
    exact congrArg Subtype.val (V.assoc ⟨u.1, hmemA u⟩ ⟨v.1, hmemA v⟩ ⟨w.1, hmemA w⟩)
  · have htop : (⟨(⊤ : I.range).1, hmemA ⊤⟩ : A) = ⊤ := rfl
    change (V ⟨u.1, hmemA u⟩ ⟨(⊤ : I.range).1, hmemA ⊤⟩ : A).1 = u.1
    rw [htop]
    exact congrArg Subtype.val (V.map_top_right ⟨u.1, hmemA u⟩)

/-- Application formula for `TNorm.transportSubtrellisRange`. -/
theorem transportSubtrellisRange_apply {A : Set α} (hfin : A.Finite)
    (hbot : (⊥ : α) ∈ A) (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A)
    (V : @TNorm A _ _ (instPsosetSubtype (· ∈ A)) (BoundedPsoset.subtypeBot hbot)
      (BoundedPsoset.ofFiniteSubtrellisTop hfin hbot hrtr hsub)
      (BoundedPsoset.ofFiniteSubtrellis hfin hbot hrtr hsub))
    (u v : (subtrellisInterior A hfin hbot hrtr hsub).range) :
    (transportSubtrellisRange hfin hbot hrtr hsub V u v : α) =
      (V ⟨u.1, (Set.ext_iff.mp (range_subtrellisInterior A hfin hbot hrtr hsub) u.1).mp u.2⟩
        ⟨v.1, (Set.ext_iff.mp (range_subtrellisInterior A hfin hbot hrtr hsub) v.1).mp v.2⟩ :
        α) := by rfl

/-- **Subtrellis extension t-norm** `T^{[A, V]}` induced by a finite subtrellis
`A ⊆ Psoset.rightTransitiveSet α` containing `⊥` and a t-norm `V` on `(A, ≤, ⊥, λ_A(⊤))`. -/
noncomputable def ofSubtrellisWith {A : Set α} (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A)
    (V : @TNorm A _ _ (instPsosetSubtype (· ∈ A)) (BoundedPsoset.subtypeBot hbot)
      (BoundedPsoset.ofFiniteSubtrellisTop hfin hbot hrtr hsub)
      (BoundedPsoset.ofFiniteSubtrellis hfin hbot hrtr hsub)) : TNorm α :=
  (subtrellisInterior A hfin hbot hrtr hsub).extend
    (by rw [range_subtrellisInterior]; exact hrtr)
    (transportSubtrellisRange hfin hbot hrtr hsub V)

/-- Defining piecewise formula for `TNorm.ofSubtrellisWith`. -/
theorem ofSubtrellisWith_apply {A : Set α} (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A)
    (V : @TNorm A _ _ (instPsosetSubtype (· ∈ A)) (BoundedPsoset.subtypeBot hbot)
      (BoundedPsoset.ofFiniteSubtrellisTop hfin hbot hrtr hsub)
      (BoundedPsoset.ofFiniteSubtrellis hfin hbot hrtr hsub)) (x y : α) :
    ofSubtrellisWith hfin hbot hrtr hsub V x y = (by
      classical
      exact if x = ⊤ then y else if y = ⊤ then x else
        (V ⟨subtrellisLambda A hfin hbot hrtr x, subtrellisLambda_mem hfin hbot hrtr hsub.2 x⟩
          ⟨subtrellisLambda A hfin hbot hrtr y,
            subtrellisLambda_mem hfin hbot hrtr hsub.2 y⟩ : α)) := by
  classical
  let _ : Psoset A := instPsosetSubtype (· ∈ A)
  let _ : Bot A := BoundedPsoset.subtypeBot hbot
  let _ : Top A := BoundedPsoset.ofFiniteSubtrellisTop hfin hbot hrtr hsub
  let _ : BoundedPsoset A := BoundedPsoset.ofFiniteSubtrellis hfin hbot hrtr hsub
  dsimp only [ofSubtrellisWith]
  rw [InteriorOperator.extend_apply]
  by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [hx, hy, transportSubtrellisRange]

/-- Detailed four-branch piecewise formula for `TNorm.ofSubtrellisWith`. -/
theorem ofSubtrellisWith_apply_details {A : Set α} (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A)
    (V : @TNorm A _ _ (instPsosetSubtype (· ∈ A)) (BoundedPsoset.subtypeBot hbot)
      (BoundedPsoset.ofFiniteSubtrellisTop hfin hbot hrtr hsub)
      (BoundedPsoset.ofFiniteSubtrellis hfin hbot hrtr hsub)) (x y : α) :
    ofSubtrellisWith hfin hbot hrtr hsub V x y = (by
      classical
      exact if x = ⊤ then y else if y = ⊤ then x else
        if h : x ∈ A ∧ y ∈ A then (V ⟨x, h.1⟩ ⟨y, h.2⟩ : α) else
        (V ⟨subtrellisLambda A hfin hbot hrtr x, subtrellisLambda_mem hfin hbot hrtr hsub.2 x⟩
          ⟨subtrellisLambda A hfin hbot hrtr y,
            subtrellisLambda_mem hfin hbot hrtr hsub.2 y⟩ : α)) := by
  classical
  rw [ofSubtrellisWith_apply]
  by_cases hx : x = ⊤
  · simp [hx]
  by_cases hy : y = ⊤
  · simp [hx, hy]
  simp only [hx, hy, ↓reduceIte]; split_ifs with hmem
  · congr 2
    · exact Subtype.ext (subtrellisLambda_eq_self_of_mem A hfin hbot hrtr hmem.1)
    · exact Subtype.ext (subtrellisLambda_eq_self_of_mem A hfin hbot hrtr hmem.2)
  · rfl

/-- **Meet-based subtrellis t-norm** `T^{[A]}` induced by a finite subtrellis
`A ⊆ Psoset.rightTransitiveSet α` containing `⊥`. -/
noncomputable def ofSubtrellis (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A) : TNorm α :=
  (subtrellisInterior A hfin hbot hrtr hsub).extendMeet
    (by rw [range_subtrellisInterior]; exact hrtr)

/-- Piecewise formula for `TNorm.ofSubtrellis`: `y` if `x = ⊤`, `x` if `y = ⊤`, and `λ_A(x ⊓ y)`
otherwise. -/
theorem ofSubtrellis_apply (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A) (x y : α) :
    ofSubtrellis A hfin hbot hrtr hsub x y = (by
      classical
      exact if x = ⊤ then y else if y = ⊤ then x else
        subtrellisLambda A hfin hbot hrtr (x ⊓ y)) :=
  (subtrellisInterior A hfin hbot hrtr hsub).extendMeet_apply _ x y

/-- Detailed four-branch piecewise formula for `TNorm.ofSubtrellis`: `y` if `x = ⊤`, `x` if
`y = ⊤`, `x ⊓ y` if `x, y ∈ A \ {⊤}`, and `λ_A(x ⊓ y)` otherwise. -/
theorem ofSubtrellis_apply_details (A : Set α) (hfin : A.Finite) (hbot : (⊥ : α) ∈ A)
    (hrtr : A ⊆ Psoset.rightTransitiveSet α) (hsub : IsSubTrellis A) (x y : α) :
    ofSubtrellis A hfin hbot hrtr hsub x y = (by
      classical
      exact if x = ⊤ then y else if y = ⊤ then x else
        if x ∈ A ∧ y ∈ A then x ⊓ y else subtrellisLambda A hfin hbot hrtr (x ⊓ y)) := by
  classical
  rw [ofSubtrellis_apply]
  by_cases hx : x = ⊤
  · simp [hx]
  by_cases hy : y = ⊤
  · simp [hx, hy]
  simp only [hx, hy, ↓reduceIte]; split_ifs with hmem
  · change (subtrellisInterior A hfin hbot hrtr hsub) (x ⊓ y) = x ⊓ y
    rw [InteriorOperator.map_inf, subtrellisInterior_apply, subtrellisInterior_apply,
      subtrellisLambda_eq_self_of_mem A hfin hbot hrtr hmem.1,
      subtrellisLambda_eq_self_of_mem A hfin hbot hrtr hmem.2]
  · rfl

end TNorm
end SubtrellisLambda

end PaperLib.Order
