module

public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.GroupTheory.Coxeter.Center.Component
public import PaperLib.GroupTheory.Coxeter.TitsCone

/-!
# Root-Sign Constancy and Classification of Centers of Irreducible Coxeter Groups

Building on `PaperLib.GroupTheory.Coxeter.Center.Component`, this module proves that the center
`Subgroup.center W` of an arbitrary Coxeter system `cs : CoxeterSystem M W` is an elementary
abelian `2`-group acting by componentwise constant signs on simple roots, classifies the center of
every irreducible Coxeter group, and constructs concrete separation witnesses:

1. **Root-sign constancy and exponent two of the center**:
   for every `z ∈ Subgroup.center W` and `i : B`, `cs.geometricRepresentation z` sends the simple
   root `αᵢ` to `±αᵢ`, the sign agrees across edges and connected components of `M.graph`, and
   `z * z = 1`.
2. **Classification of centers of irreducible Coxeter groups**:
   when `M.IsIrreducible`, every `z ∈ Subgroup.center W` satisfies either `z = 1` or
   `cs.geometricRepresentation z = -LinearMap.id`, in which case `W` is finite and `cs.IsLongest z`;
   hence `Nat.card (Subgroup.center W) ≤ 2`, infinite irreducible Coxeter groups are centerless, and
   finite irreducible Coxeter groups have center `Subgroup.zpowers cs.longestElement` of order `2`
   if and only if `cs.longestElement` acts as `-LinearMap.id`, and `⊥` otherwise.
3. **Non-vacuity witnesses**:
   concrete nontrivial witnesses for finite irreducible centerless (`TauCeti.permCoxeterSystem 3`),
   finite irreducible order-two center (`(CoxeterMatrix.B 2).toCoxeterSystem`), infinite irreducible
   centerless (`CoxeterMatrix.infiniteDihedral.toCoxeterSystem`), and reducible normal-parabolic
   splitting (`(CoxeterMatrix.I 0).toCoxeterSystem`).

## Main declarations

* `CoxeterSystem.geometricRepresentation_single_eq_or_eq_neg_of_mem_center`,
  `CoxeterSystem.geometricRepresentation_single_eq_iff_of_adj`,
  `CoxeterSystem.mul_self_eq_one_of_mem_center`: simple-root sign action, edge/component sign
  constancy, and exponent two for arbitrary central elements.
* `CoxeterSystem.eq_one_or_isLongest_of_mem_center`, `CoxeterSystem.natCard_center_le_two`,
  `CoxeterSystem.center_eq_bot_of_isIrreducible_of_infinite`,
  `CoxeterSystem.longestElement_mem_center_iff`,
  `CoxeterSystem.center_eq_zpowers_longestElement_of_neg_id`,
  `CoxeterSystem.center_eq_bot_of_not_neg_id`: classification of the center of an irreducible
  Coxeter group.
-/

public section

namespace CoxeterSystem

/-! ### Root-sign constancy and elementary abelian `2`-group structure of the center -/

section CenterSign

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every central element `z ∈ Subgroup.center W` of an arbitrary Coxeter system acts on each
simple root `αᵢ` as either `αᵢ` or `-αᵢ`. -/
theorem geometricRepresentation_single_eq_or_eq_neg_of_mem_center {z : W}
    (hz : z ∈ Subgroup.center W) (i : B) :
    cs.geometricRepresentation z (Finsupp.single i 1) = Finsupp.single i 1 ∨
      cs.geometricRepresentation z (Finsupp.single i 1) = -Finsupp.single i 1 := by
  have hcomm : cs.simple i * z = z * cs.simple i := Subgroup.mem_center_iff.mp hz (cs.simple i)
  have hconj : z * cs.simple i * z⁻¹ = cs.simple i := by
    rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
  set γ : B →₀ ℝ := cs.geometricRepresentation z (Finsupp.single i 1)
  have hγ_root : γ ∈ cs.geometricRoots := cs.mem_geometricRoots.mpr ⟨z, i, rfl⟩
  rcases cs.pos_or_neg_of_mem_geometricRoots hγ_root with hpos | hneg
  · left
    let β : cs.posGeometricRoots := ⟨γ, cs.mem_posGeometricRoots.mpr ⟨hγ_root, hpos⟩⟩
    have h1 : (cs.reflectionOfPosRoot β : W) = cs.simple i :=
      (cs.reflectionOfPosRoot_coe_of_eq (β := β) (u := z) (i := i) rfl).trans hconj
    have h2 :
        (cs.reflectionOfPosRoot ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩ : W) =
          cs.simple i :=
      cs.reflectionOfPosRoot_single i
    exact congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext (h1.trans h2.symm)))
  · right
    have hmul : cs.geometricRepresentation (z * cs.simple i) (Finsupp.single i 1) = -γ :=
      cs.geometricRepresentation_mul_simple_single z i
    have hroot' : -γ ∈ cs.geometricRoots := cs.neg_mem_geometricRoots_iff.mpr hγ_root
    let β : cs.posGeometricRoots := ⟨-γ, cs.mem_posGeometricRoots.mpr ⟨hroot', neg_pos.mpr hneg⟩⟩
    have h1 : (cs.reflectionOfPosRoot β : W) = cs.simple i := by
      rw [cs.reflectionOfPosRoot_coe_of_eq (β := β) (u := z * cs.simple i) (i := i) hmul]
      simpa [mul_assoc] using hconj
    have h2 :
        (cs.reflectionOfPosRoot ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩ : W) =
          cs.simple i :=
      cs.reflectionOfPosRoot_single i
    have heq : -γ = Finsupp.single i 1 :=
      congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext (h1.trans h2.symm)))
    exact neg_eq_iff_eq_neg.mp heq

private lemma geometricRepresentation_single_eq_of_adj_aux {z : W}
    (hz : z ∈ Subgroup.center W) {i j : B} (hadj : M.graph.Adj i j)
    (hi : cs.geometricRepresentation z (Finsupp.single i 1) = Finsupp.single i 1) :
    cs.geometricRepresentation z (Finsupp.single j 1) = Finsupp.single j 1 := by
  rcases cs.geometricRepresentation_single_eq_or_eq_neg_of_mem_center hz j with hj | hj
  · exact hj
  · exfalso
    have hform := cs.geometricForm_geometricRepresentation z
      (Finsupp.single i 1) (Finsupp.single j 1)
    rw [hi, hj, map_neg] at hform
    have hzero : M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) = 0 := by linarith
    exact M.geometricForm_single_single_ne_zero_of_adj hadj hzero

/-- Edge sign constancy: for `z ∈ Subgroup.center W` and adjacent vertices `i, j` in `M.graph`,
`z` fixes `αᵢ` if and only if `z` fixes `αⱼ`. -/
theorem geometricRepresentation_single_eq_iff_of_adj {z : W} (hz : z ∈ Subgroup.center W)
    {i j : B} (hadj : M.graph.Adj i j) :
    cs.geometricRepresentation z (Finsupp.single i 1) = Finsupp.single i 1 ↔
      cs.geometricRepresentation z (Finsupp.single j 1) = Finsupp.single j 1 :=
  ⟨geometricRepresentation_single_eq_of_adj_aux cs hz hadj,
    geometricRepresentation_single_eq_of_adj_aux cs hz hadj.symm⟩

/-- Edge sign constancy (negative form): for `z ∈ Subgroup.center W` and adjacent vertices `i, j`
in `M.graph`, `z` negates `αᵢ` if and only if `z` negates `αⱼ`. -/
theorem geometricRepresentation_single_eq_neg_iff_of_adj {z : W} (hz : z ∈ Subgroup.center W)
    {i j : B} (hadj : M.graph.Adj i j) :
    cs.geometricRepresentation z (Finsupp.single i 1) = -Finsupp.single i 1 ↔
      cs.geometricRepresentation z (Finsupp.single j 1) = -Finsupp.single j 1 := by
  have hne (k : B) : (Finsupp.single k (1 : ℝ)) ≠ -Finsupp.single k 1 := fun h ↦ by
    have hpos := (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots k)).2
    have hneg : Finsupp.single k (1 : ℝ) < 0 := h ▸ neg_lt_zero.mpr hpos
    exact lt_asymm hpos hneg
  rcases cs.geometricRepresentation_single_eq_or_eq_neg_of_mem_center hz i with hi | hi <;>
    rcases cs.geometricRepresentation_single_eq_or_eq_neg_of_mem_center hz j with hj | hj
  · simp [hi, hj, hne i, hne j]
  · exact False.elim (hne j
      (((cs.geometricRepresentation_single_eq_iff_of_adj hz hadj).mp hi).symm.trans hj))
  · exact False.elim (hne i
      (((cs.geometricRepresentation_single_eq_iff_of_adj hz hadj).mpr hj).symm.trans hi))
  · simp [hi, hj]

/-- Walk sign constancy: for `z ∈ Subgroup.center W`, if `i` and `j` lie in the same connected
component of `M.graph`, then `z` fixes `αᵢ` if and only if `z` fixes `αⱼ`. -/
theorem geometricRepresentation_single_eq_iff_of_reachable {z : W} (hz : z ∈ Subgroup.center W)
    {i j : B} (hreach : M.graph.Reachable i j) :
    cs.geometricRepresentation z (Finsupp.single i 1) = Finsupp.single i 1 ↔
      cs.geometricRepresentation z (Finsupp.single j 1) = Finsupp.single j 1 := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih =>
    exact (cs.geometricRepresentation_single_eq_iff_of_adj hz hadj).trans ih

/-- Walk sign constancy (negative form): for `z ∈ Subgroup.center W`, if `i` and `j` lie in the
same connected component of `M.graph`, then `z` negates `αᵢ` if and only if `z` negates `αⱼ`. -/
theorem geometricRepresentation_single_eq_neg_iff_of_reachable {z : W} (hz : z ∈ Subgroup.center W)
    {i j : B} (hreach : M.graph.Reachable i j) :
    cs.geometricRepresentation z (Finsupp.single i 1) = -Finsupp.single i 1 ↔
      cs.geometricRepresentation z (Finsupp.single j 1) = -Finsupp.single j 1 := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih =>
    exact (cs.geometricRepresentation_single_eq_neg_iff_of_adj hz hadj).trans ih

/-- Connected-component sign constancy: for every `z ∈ Subgroup.center W` and every connected
component `C` of `M.graph`, either `z` fixes every simple root in `C.supp` or `z` negates every
simple root in `C.supp`. -/
theorem forall_mem_supp_geometricRepresentation_single_eq_or_eq_neg {z : W}
    (hz : z ∈ Subgroup.center W) (C : M.graph.ConnectedComponent) :
    (∀ i ∈ C.supp, cs.geometricRepresentation z (Finsupp.single i 1) = Finsupp.single i 1) ∨
      (∀ i ∈ C.supp, cs.geometricRepresentation z (Finsupp.single i 1) = -Finsupp.single i 1) := by
  obtain ⟨i₀, hi₀⟩ := C.nonempty_supp
  rcases cs.geometricRepresentation_single_eq_or_eq_neg_of_mem_center hz i₀ with hpos | hneg
  · exact Or.inl fun i hi ↦
      (cs.geometricRepresentation_single_eq_iff_of_reachable hz
        (C.reachable_of_mem_supp hi₀ hi)).mp hpos
  · exact Or.inr fun i hi ↦
      (cs.geometricRepresentation_single_eq_neg_iff_of_reachable hz
        (C.reachable_of_mem_supp hi₀ hi)).mp hneg

/-- Every central element `z ∈ Subgroup.center W` of an arbitrary Coxeter group satisfies
`z * z = 1`; hence `Subgroup.center W` is an elementary abelian `2`-group. -/
theorem mul_self_eq_one_of_mem_center (cs : CoxeterSystem M W) {z : W}
    (hz : z ∈ Subgroup.center W) :
    z * z = 1 := by
  apply cs.geometricRepresentation_injective
  rw [map_mul, map_one]
  refine LinearMap.ext fun v ↦ ?_
  rw [mul_apply_eq_comp, one_apply_eq_self]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [map_add, hu, hw]
  | single i a =>
    have hsmul : Finsupp.single i a = a • Finsupp.single i (1 : ℝ) := by simp
    rw [hsmul, map_smul, map_smul]
    congr 1
    rcases cs.geometricRepresentation_single_eq_or_eq_neg_of_mem_center hz i with hi | hi
    · rw [hi, hi]
    · rw [hi, map_neg, hi, neg_neg]

/-- Every central element `z ∈ Subgroup.center W` satisfies `z ^ 2 = 1`. -/
theorem pow_two_eq_one_of_mem_center (cs : CoxeterSystem M W) {z : W}
    (hz : z ∈ Subgroup.center W) :
    z ^ 2 = 1 := by
  rw [pow_two, cs.mul_self_eq_one_of_mem_center hz]

/-- Every central element `z ∈ Subgroup.center W` equals its own inverse. -/
theorem inv_eq_self_of_mem_center (cs : CoxeterSystem M W) {z : W}
    (hz : z ∈ Subgroup.center W) :
    z⁻¹ = z :=
  (eq_inv_of_mul_eq_one_left (cs.mul_self_eq_one_of_mem_center hz)).symm

end CenterSign

/-! ### Classification of the center of an irreducible Coxeter group -/

section IrreducibleCenter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- An element `z : W` acts as `-id` on the geometric representation space `B →₀ ℝ` if and only if
it negates every simple root `αᵢ`. -/
theorem forall_geometricRepresentation_eq_neg_iff_forall_single {z : W} :
    (∀ v : B →₀ ℝ, cs.geometricRepresentation z v = -v) ↔
      ∀ i : B, cs.geometricRepresentation z (Finsupp.single i 1) = -Finsupp.single i 1 := by
  refine ⟨fun h i ↦ h (Finsupp.single i 1), fun h v ↦ ?_⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => rw [map_add, hu, hw, neg_add]
  | single i a =>
    have hsmul : Finsupp.single i a = a • Finsupp.single i (1 : ℝ) := by simp
    rw [hsmul, map_smul, h i, smul_neg]

/-- Any element `z : W` acting as `-id` on `B →₀ ℝ` lies in `Subgroup.center W`. -/
theorem mem_center_of_forall_geometricRepresentation_eq_neg {z : W}
    (hneg : ∀ v : B →₀ ℝ, cs.geometricRepresentation z v = -v) :
    z ∈ Subgroup.center W := by
  refine Subgroup.mem_center_iff.mpr fun g ↦ cs.geometricRepresentation_injective ?_
  refine LinearMap.ext fun v ↦ ?_
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hneg v, map_neg,
    hneg (cs.geometricRepresentation g v)]

/-- If `z : W` acts as `-id` on `B →₀ ℝ`, then its root inversion set equals the set of all
positive geometric roots. -/
theorem rootInversions_eq_posGeometricRoots_of_neg_id {z : W}
    (hneg : ∀ v : B →₀ ℝ, cs.geometricRepresentation z v = -v) :
    cs.rootInversions z = cs.posGeometricRoots := by
  have hz : z ∈ Subgroup.center W := cs.mem_center_of_forall_geometricRepresentation_eq_neg hneg
  have hzinv : z⁻¹ = z := cs.inv_eq_self_of_mem_center hz
  ext β
  rw [cs.mem_rootInversions, hzinv, hneg β, cs.neg_mem_negGeometricRoots_iff, and_self]

/-- If `z : W` acts as `-id` on `B →₀ ℝ`, then `W` is finite. -/
theorem finite_of_forall_geometricRepresentation_eq_neg (cs : CoxeterSystem M W) {z : W}
    (hneg : ∀ v : B →₀ ℝ, cs.geometricRepresentation z v = -v) :
    Finite W := by
  have hfin : cs.posGeometricRoots.Finite :=
    cs.rootInversions_eq_posGeometricRoots_of_neg_id hneg ▸ cs.finite_rootInversions z
  exact cs.posGeometricRoots_finite_iff_finite.mp hfin

/-- If `z : W` acts as `-id` on `B →₀ ℝ`, then `z` is the unique longest element of `cs`. -/
theorem isLongest_of_forall_geometricRepresentation_eq_neg {z : W}
    (hneg : ∀ v : B →₀ ℝ, cs.geometricRepresentation z v = -v) :
    cs.IsLongest z := by
  have : Finite W := cs.finite_of_forall_geometricRepresentation_eq_neg hneg
  have hroots := cs.rootInversions_eq_posGeometricRoots_of_neg_id hneg
  have hleft : cs.leftInversions z = {t : W | cs.IsReflection t} := by
    ext t
    refine ⟨fun ht ↦ cs.isReflection_of_mem_leftInversions ht, fun ht ↦ ?_⟩
    let β : cs.posGeometricRoots := cs.reflectionOfPosRoot.symm ⟨t, ht⟩
    have hβt : (cs.reflectionOfPosRoot β : W) = t :=
      congrArg Subtype.val (cs.reflectionOfPosRoot.apply_symm_apply ⟨t, ht⟩)
    rw [← hβt, cs.mem_leftInversions_reflectionOfPosRoot_iff, hroots]
    exact β.2
  have heq : z = cs.longestElement :=
    cs.leftInversions_injective (hleft.trans cs.leftInversions_longestElement.symm)
  exact heq ▸ cs.isLongest_longestElement

/-- When `M` is irreducible, every central element `z ∈ Subgroup.center W` acts on the geometric
representation space as either `1` (`LinearMap.id`) or `-LinearMap.id`. -/
theorem geometricRepresentation_eq_one_or_eq_neg_id_of_mem_center (hM : M.IsIrreducible) {z : W}
    (hz : z ∈ Subgroup.center W) :
    cs.geometricRepresentation z = 1 ∨ cs.geometricRepresentation z = -LinearMap.id := by
  obtain ⟨i₀⟩ := hM.nonempty
  rcases cs.geometricRepresentation_single_eq_or_eq_neg_of_mem_center hz i₀ with hpos | hneg
  · left
    refine LinearMap.ext fun v ↦ ?_
    rw [one_apply_eq_self]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [map_add, hu, hw]
    | single i a =>
      have hi : cs.geometricRepresentation z (Finsupp.single i 1) = Finsupp.single i 1 :=
        (cs.geometricRepresentation_single_eq_iff_of_reachable hz (hM.reachable i₀ i)).mp hpos
      have hsmul : Finsupp.single i a = a • Finsupp.single i (1 : ℝ) := by simp
      rw [hsmul, map_smul, hi]
  · right
    refine LinearMap.ext fun v ↦ ?_
    rw [LinearMap.neg_apply, LinearMap.id_apply]
    refine cs.forall_geometricRepresentation_eq_neg_iff_forall_single.mpr (fun i ↦ ?_) v
    exact (cs.geometricRepresentation_single_eq_neg_iff_of_reachable hz
      (hM.reachable i₀ i)).mp hneg

/-- Irreducible central element dichotomy: if `M.IsIrreducible` and `z ∈ Subgroup.center W`, then
either `z = 1` or `z` acts as `-id` on `B →₀ ℝ` and satisfies `cs.IsLongest z`. -/
theorem eq_one_or_isLongest_of_mem_center (hM : M.IsIrreducible) {z : W}
    (hz : z ∈ Subgroup.center W) :
    z = 1 ∨ (cs.IsLongest z ∧ ∀ v, cs.geometricRepresentation z v = -v) := by
  rcases cs.geometricRepresentation_eq_one_or_eq_neg_id_of_mem_center hM hz with h1 | hneg
  · exact Or.inl (cs.geometricRepresentation_injective (h1.trans (map_one _).symm))
  · have hneg' : ∀ v, cs.geometricRepresentation z v = -v := fun v ↦ by
      simpa using LinearMap.congr_fun hneg v
    exact Or.inr ⟨cs.isLongest_of_forall_geometricRepresentation_eq_neg hneg', hneg'⟩

/-- If an irreducible Coxeter system admits a nontrivial central element, then `W` is finite. -/
theorem finite_of_mem_center_of_ne_one (cs : CoxeterSystem M W) (hM : M.IsIrreducible) {z : W}
    (hz : z ∈ Subgroup.center W) (hz1 : z ≠ 1) :
    Finite W := by
  rcases cs.eq_one_or_isLongest_of_mem_center hM hz with rfl | ⟨-, hneg⟩
  · exact False.elim (hz1 rfl)
  · exact cs.finite_of_forall_geometricRepresentation_eq_neg hneg

private lemma injective_center_equiv_one (cs : CoxeterSystem M W) (hM : M.IsIrreducible)
    {z₁ z₂ : Subgroup.center W} (hiff : ((z₁ : W) = 1) ↔ ((z₂ : W) = 1)) : z₁ = z₂ := by
  by_cases h₁ : (z₁ : W) = 1
  · exact Subtype.ext (h₁.trans (hiff.mp h₁).symm)
  · have h₂ : (z₂ : W) ≠ 1 := mt hiff.mpr h₁
    have hl₁ := (cs.eq_one_or_isLongest_of_mem_center hM z₁.2).resolve_left h₁
    have hl₂ := (cs.eq_one_or_isLongest_of_mem_center hM z₂.2).resolve_left h₂
    exact Subtype.ext (hl₁.1.unique hl₂.1)

/-- The center of any irreducible Coxeter group is finite. -/
theorem finite_center_of_isIrreducible (cs : CoxeterSystem M W) (hM : M.IsIrreducible) :
    Finite (Subgroup.center W) := by
  classical
  refine Finite.of_injective (fun z : Subgroup.center W ↦ if (z : W) = 1 then (0 : Fin 2) else 1)
    fun z₁ z₂ h ↦ injective_center_equiv_one cs hM ?_
  dsimp only at h
  split_ifs at h with h₁ h₂ h₂
  · exact ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩
  · exact False.elim (Fin.zero_ne_one h)
  · exact False.elim (Fin.zero_ne_one h.symm)
  · exact ⟨fun h' ↦ False.elim (h₁ h'), fun h' ↦ False.elim (h₂ h')⟩

/-- For any irreducible Coxeter group, `Nat.card (Subgroup.center W) ≤ 2`. -/
theorem natCard_center_le_two (cs : CoxeterSystem M W) (hM : M.IsIrreducible) :
    Nat.card (Subgroup.center W) ≤ 2 := by
  classical
  refine (Nat.card_le_card_of_injective
    (fun z : Subgroup.center W ↦ if (z : W) = 1 then (0 : Fin 2) else 1) ?_).trans (by simp)
  intro z₁ z₂ h
  refine injective_center_equiv_one cs hM ?_
  dsimp only at h
  split_ifs at h with h₁ h₂ h₂
  · exact ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩
  · exact False.elim (Fin.zero_ne_one h)
  · exact False.elim (Fin.zero_ne_one h.symm)
  · exact ⟨fun h' ↦ False.elim (h₁ h'), fun h' ↦ False.elim (h₂ h')⟩

/-- Every infinite irreducible Coxeter group has trivial center. -/
theorem center_eq_bot_of_isIrreducible_of_infinite (cs : CoxeterSystem M W)
    (hM : M.IsIrreducible) [Infinite W] :
    Subgroup.center W = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ Subgroup.mem_bot.mpr ?_
  by_contra hz1
  have : Finite W := cs.finite_of_mem_center_of_ne_one hM hz hz1
  exact not_finite W

/-- In a finite Coxeter system over a nonempty index set `B`, the longest element is distinct from
`1`. -/
theorem longestElement_ne_one [Finite W] [Nonempty B] : cs.longestElement ≠ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty B›
  intro h1
  have hd : cs.IsRightDescent cs.longestElement i₀ :=
    cs.isLongest_longestElement.isRightDescent i₀
  have hlen := cs.isRightDescent_iff.mp hd
  rw [h1, cs.length_one] at hlen
  omega

/-- In a finite Coxeter system over a nonempty index set `B`, `cs.longestElement` has order `2`. -/
theorem orderOf_longestElement [Finite W] [Nonempty B] : orderOf cs.longestElement = 2 := by
  have hsq : cs.longestElement ^ 2 = 1 := pow_two cs.longestElement ▸ cs.longestElement_mul_self
  have hdvd : orderOf cs.longestElement ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hle : orderOf cs.longestElement ≤ 2 := Nat.le_of_dvd zero_lt_two hdvd
  have hpos : 0 < orderOf cs.longestElement :=
    Nat.pos_of_dvd_of_pos hdvd zero_lt_two
  have hne1 : orderOf cs.longestElement ≠ 1 :=
    mt orderOf_eq_one_iff.mp cs.longestElement_ne_one
  omega

/-- In any finite Coxeter system, `cs.longestElement` belongs to `Subgroup.center W` if and only if
it negates every simple root `αᵢ`. -/
theorem longestElement_mem_center_iff_forall_single [Finite W] :
    cs.longestElement ∈ Subgroup.center W ↔
      ∀ i : B, cs.geometricRepresentation cs.longestElement (Finsupp.single i 1) =
        -Finsupp.single i 1 := by
  refine ⟨fun hw₀ i ↦ ?_, fun h ↦
    cs.mem_center_of_forall_geometricRepresentation_eq_neg
      (cs.forall_geometricRepresentation_eq_neg_iff_forall_single.mpr h)⟩
  have hlt : cs.geometricRepresentation cs.longestElement (Finsupp.single i 1) < 0 :=
    (cs.geometricRepresentation_single_neg_iff cs.longestElement i).mpr
      (cs.isLongest_longestElement.isRightDescent i)
  rcases cs.geometricRepresentation_single_eq_or_eq_neg_of_mem_center hw₀ i with hpos | hneg
  · exfalso
    rw [hpos] at hlt
    exact lt_asymm (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2 hlt
  · exact hneg

/-- In any finite Coxeter system, `cs.longestElement` belongs to `Subgroup.center W` if and only if
it acts as `-id` on the geometric representation space `B →₀ ℝ`. -/
theorem longestElement_mem_center_iff [Finite W] :
    cs.longestElement ∈ Subgroup.center W ↔
      ∀ v, cs.geometricRepresentation cs.longestElement v = -v := by
  rw [cs.longestElement_mem_center_iff_forall_single,
    cs.forall_geometricRepresentation_eq_neg_iff_forall_single]

/-- In a finite irreducible Coxeter system whose longest element acts as `-id`, the center equals
the cyclic subgroup generated by `cs.longestElement`. -/
theorem center_eq_zpowers_longestElement_of_neg_id [Finite W] (hM : M.IsIrreducible)
    (hneg : ∀ v, cs.geometricRepresentation cs.longestElement v = -v) :
    Subgroup.center W = Subgroup.zpowers cs.longestElement := by
  refine le_antisymm (fun z hz ↦ ?_)
    (Subgroup.zpowers_le.mpr (cs.longestElement_mem_center_iff.mpr hneg))
  rcases cs.eq_one_or_isLongest_of_mem_center hM hz with rfl | ⟨hl, -⟩
  · exact one_mem _
  · rw [cs.eq_longestElement_of_isLongest hl]
    exact Subgroup.mem_zpowers cs.longestElement

/-- In a finite irreducible Coxeter system,
`Subgroup.center W = Subgroup.zpowers cs.longestElement` if and only if `cs.longestElement` acts as
`-id` on `B →₀ ℝ`. -/
theorem center_eq_zpowers_longestElement_iff [Finite W] (hM : M.IsIrreducible) :
    Subgroup.center W = Subgroup.zpowers cs.longestElement ↔
      ∀ v, cs.geometricRepresentation cs.longestElement v = -v := by
  refine ⟨fun h ↦ cs.longestElement_mem_center_iff.mp ?_,
    cs.center_eq_zpowers_longestElement_of_neg_id hM⟩
  rw [h]
  exact Subgroup.mem_zpowers cs.longestElement

/-- In a finite irreducible Coxeter system whose longest element acts as `-id`, the center has
cardinality `2`. -/
theorem natCard_center_eq_two_of_neg_id [Finite W] (hM : M.IsIrreducible)
    (hneg : ∀ v, cs.geometricRepresentation cs.longestElement v = -v) :
    Nat.card (Subgroup.center W) = 2 := by
  have : Nonempty B := hM.nonempty
  rw [cs.center_eq_zpowers_longestElement_of_neg_id hM hneg, Nat.card_zpowers,
    cs.orderOf_longestElement]

/-- In a finite irreducible Coxeter system whose longest element does not act as `-id`, the center
is trivial. -/
theorem center_eq_bot_of_not_neg_id [Finite W] (hM : M.IsIrreducible)
    (hnot : ¬ ∀ v, cs.geometricRepresentation cs.longestElement v = -v) :
    Subgroup.center W = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ Subgroup.mem_bot.mpr ?_
  rcases cs.eq_one_or_isLongest_of_mem_center hM hz with rfl | ⟨hl, hneg⟩
  · rfl
  · exact False.elim (hnot (cs.eq_longestElement_of_isLongest hl ▸ hneg))

/-- In a finite irreducible Coxeter system, the center has cardinality `2` if and only if
`cs.longestElement` acts as `-id` on `B →₀ ℝ`. -/
theorem natCard_center_eq_two_iff [Finite W] (hM : M.IsIrreducible) :
    Nat.card (Subgroup.center W) = 2 ↔
      ∀ v, cs.geometricRepresentation cs.longestElement v = -v := by
  refine ⟨fun hcard ↦ ?_, cs.natCard_center_eq_two_of_neg_id hM⟩
  by_contra hnot
  rw [cs.center_eq_bot_of_not_neg_id hM hnot] at hcard
  simp at hcard

/-- In a finite irreducible Coxeter system, `Subgroup.center W = ⊥` if and only if
`cs.longestElement` does not act as `-id` on `B →₀ ℝ`. -/
theorem center_eq_bot_iff_not_neg_id [Finite W] (hM : M.IsIrreducible) :
    Subgroup.center W = ⊥ ↔ ¬ ∀ v, cs.geometricRepresentation cs.longestElement v = -v := by
  have : Nonempty B := hM.nonempty
  refine ⟨fun hbot hneg ↦ ?_, cs.center_eq_bot_of_not_neg_id hM⟩
  have hmem : cs.longestElement ∈ Subgroup.center W := cs.longestElement_mem_center_iff.mpr hneg
  rw [hbot, Subgroup.mem_bot] at hmem
  exact cs.longestElement_ne_one hmem

end IrreducibleCenter

end CoxeterSystem

/-! ### Non-vacuity and separation witnesses (`A₂`, `B₂`, `I₂(∞)`, and `I₂(2)`) -/

namespace CoxeterMatrix

/-- Helper establishing irreducibility for any rank-two Coxeter matrix on `Fin 2` whose
off-diagonal entry is not `2`. -/
private lemma isIrreducible_fin_two_of_ne_two {M : CoxeterMatrix (Fin 2)} (h01 : M 0 1 ≠ 2) :
    M.IsIrreducible := by
  have hadj : M.graph.Adj 0 1 := M.graph_adj.mpr ⟨by decide, h01⟩
  refine isIrreducible_iff.mpr ((SimpleGraph.connected_iff M.graph).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩)
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact SimpleGraph.Reachable.refl 1

/-- The type-`A₂` Coxeter matrix `CoxeterMatrix.A 2` on `Fin 2` is irreducible. -/
theorem isIrreducible_A_two : (CoxeterMatrix.A 2).IsIrreducible :=
  isIrreducible_fin_two_of_ne_two (by
    rw [TauCeti.coxeterMatrixA_eq_three (Or.inl (by decide))]
    decide)

/-- The type-`B₂` Coxeter matrix `CoxeterMatrix.B 2` on `Fin 2` is irreducible. -/
theorem isIrreducible_B_two : (CoxeterMatrix.B 2).IsIrreducible :=
  isIrreducible_fin_two_of_ne_two (by decide)

/-- The infinite dihedral Coxeter matrix `CoxeterMatrix.infiniteDihedral` on `Fin 2` is
irreducible. -/
theorem isIrreducible_infiniteDihedral : infiniteDihedral.IsIrreducible :=
  isIrreducible_fin_two_of_ne_two (by rw [infiniteDihedral_zero_one]; decide)

/-- The infinite dihedral Coxeter group `CoxeterMatrix.infiniteDihedral.Group` is infinite. -/
instance instInfiniteInfiniteDihedralGroup : Infinite infiniteDihedral.Group :=
  not_finite_iff_infinite.mp not_finite_infiniteDihedral_group

private lemma bTwo_sq_act_single (i : Fin 2) :
    (CoxeterMatrix.B 2).toCoxeterSystem.geometricRepresentation
      (((CoxeterMatrix.B 2).toCoxeterSystem.simple 0 *
        (CoxeterMatrix.B 2).toCoxeterSystem.simple 1) ^ 2)
      (Finsupp.single i 1) = -Finsupp.single i 1 := by
  let M := CoxeterMatrix.B 2
  let cs := M.toCoxeterSystem
  change cs.geometricRepresentation ((cs.simple 0 * cs.simple 1) ^ 2) (Finsupp.single i 1) =
    -Finsupp.single i 1
  have hM01 : M 0 1 = 4 := by decide
  have hM10 : M 1 0 = 4 := by decide
  have hc2 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hexpand (v : Fin 2 →₀ ℝ) :
      cs.geometricRepresentation ((cs.simple 0 * cs.simple 1) ^ 2) v =
        M.geometricReflection 0
          (M.geometricReflection 1 (M.geometricReflection 0 (M.geometricReflection 1 v))) := by
    rw [pow_two, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      cs.geometricRepresentation_simple, cs.geometricRepresentation_simple]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [hexpand]
    have h1 : M.geometricReflection 1 (Finsupp.single (0 : Fin 2) 1) =
        (2 * Real.cos (Real.pi / 4)) • Finsupp.single 1 1 + (1 : ℝ) • Finsupp.single 0 1 := by
      simpa [hM10] using M.geometricReflection_apply_pair 1 0 0 1
    have h2 : M.geometricReflection 0
        ((2 * Real.cos (Real.pi / 4)) • Finsupp.single 1 1 + (1 : ℝ) • Finsupp.single 0 1) =
        (2 * Real.cos (Real.pi / 4)) • Finsupp.single 1 1 + (1 : ℝ) • Finsupp.single 0 1 := by
      rw [add_comm]
      have hp := M.geometricReflection_apply_pair 0 1 1 (2 * Real.cos (Real.pi / 4))
      rw [hM01] at hp
      have hcoef : 2 * Real.cos (Real.pi / ↑(4 : ℕ)) * (2 * Real.cos (Real.pi / 4)) - 1 = 1 := by
        push_cast
        nlinarith [hc2]
      rw [hp, hcoef, add_comm]
    have h3 : M.geometricReflection 1
        ((2 * Real.cos (Real.pi / 4)) • Finsupp.single 1 1 + (1 : ℝ) • Finsupp.single 0 1) =
        Finsupp.single 0 1 := by
      have hp := M.geometricReflection_apply_pair 1 0 (2 * Real.cos (Real.pi / 4)) 1
      rw [hM10] at hp
      have hcoef : 2 * Real.cos (Real.pi / ↑(4 : ℕ)) * 1 - 2 * Real.cos (Real.pi / 4) = 0 := by
        push_cast
        ring
      rw [hp, hcoef, zero_smul, zero_add, one_smul]
    rw [h1, h2, h3, M.geometricReflection_apply_single_self]
  · rw [hexpand, M.geometricReflection_apply_single_self]
    have h2 : M.geometricReflection 0 (-Finsupp.single (1 : Fin 2) (1 : ℝ)) =
        (-2 * Real.cos (Real.pi / 4)) • Finsupp.single 0 1 + (-1 : ℝ) • Finsupp.single 1 1 := by
      have hp := M.geometricReflection_apply_pair 0 1 0 (-1)
      rw [hM01] at hp
      have h0 : (0 : ℝ) • Finsupp.single (0 : Fin 2) 1 + (-1 : ℝ) • Finsupp.single 1 1 =
          -Finsupp.single (1 : Fin 2) (1 : ℝ) := by simp
      rw [h0] at hp
      have hcoef : 2 * Real.cos (Real.pi / ↑(4 : ℕ)) * (-1) - 0 =
          -2 * Real.cos (Real.pi / 4) := by
        push_cast
        ring
      rwa [hcoef] at hp
    have h3 : M.geometricReflection 1
        ((-2 * Real.cos (Real.pi / 4)) • Finsupp.single 0 1 + (-1 : ℝ) • Finsupp.single 1 1) =
        (-2 * Real.cos (Real.pi / 4)) • Finsupp.single 0 1 + (-1 : ℝ) • Finsupp.single 1 1 := by
      rw [add_comm]
      have hp := M.geometricReflection_apply_pair 1 0 (-1) (-2 * Real.cos (Real.pi / 4))
      rw [hM10] at hp
      have hcoef :
          2 * Real.cos (Real.pi / ↑(4 : ℕ)) * (-2 * Real.cos (Real.pi / 4)) - (-1) = -1 := by
        push_cast
        nlinarith [hc2]
      rw [hp, hcoef, add_comm]
    have h4 : M.geometricReflection 0
        ((-2 * Real.cos (Real.pi / 4)) • Finsupp.single 0 1 + (-1 : ℝ) • Finsupp.single 1 1) =
        -Finsupp.single 1 1 := by
      have hp := M.geometricReflection_apply_pair 0 1 (-2 * Real.cos (Real.pi / 4)) (-1)
      rw [hM01] at hp
      have hcoef :
          2 * Real.cos (Real.pi / ↑(4 : ℕ)) * (-1) - (-2 * Real.cos (Real.pi / 4)) = 0 := by
        push_cast
        ring
      rw [hp, hcoef, zero_smul, zero_add, neg_one_smul]
    rw [h2, h3, h4]

/-- The type-`B₂` Coxeter group `(CoxeterMatrix.B 2).Group` is finite. -/
instance instFiniteBTwoGroup : Finite (CoxeterMatrix.B 2).Group :=
  let cs := (CoxeterMatrix.B 2).toCoxeterSystem
  cs.finite_of_forall_geometricRepresentation_eq_neg
    (cs.forall_geometricRepresentation_eq_neg_iff_forall_single.mpr bTwo_sq_act_single)

/-- The type-`B₂` Coxeter group `(CoxeterMatrix.B 2).Group` is nontrivial. -/
instance instNontrivialBTwoGroup : Nontrivial (CoxeterMatrix.B 2).Group := by
  let cs := (CoxeterMatrix.B 2).toCoxeterSystem
  refine ⟨cs.simple 0, 1, fun h ↦ ?_⟩
  have hlen := congrArg cs.length h
  rw [cs.length_simple, cs.length_one] at hlen
  exact one_ne_zero hlen

end CoxeterMatrix

namespace CoxeterSystem

/-- Irreducible finite centerless witness (`A₂`): on `TauCeti.permCoxeterSystem 3`, the Coxeter
matrix `CoxeterMatrix.A 2` on `Fin 2` is irreducible, `Equiv.Perm (Fin 3)` is finite and
nontrivial, its longest element does not act as `-id`, `Subgroup.center (Equiv.Perm (Fin 3)) = ⊥`,
and the singleton standard parabolic `cs.parabolic {0}` is not normal. -/
theorem center_permCoxeterSystem_three_eq_bot :
    let cs := TauCeti.permCoxeterSystem 3
    Nontrivial (Fin 2) ∧
      Nontrivial (Equiv.Perm (Fin 3)) ∧
      Finite (Equiv.Perm (Fin 3)) ∧
      (CoxeterMatrix.A 2).IsIrreducible ∧
      (¬ ∀ v, cs.geometricRepresentation cs.longestElement v = -v) ∧
      Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ ∧
      ¬ (cs.parabolic ({0} : Set (Fin 2))).Normal := by
  let cs := TauCeti.permCoxeterSystem 3
  have hnot_neg : ¬ ∀ v, cs.geometricRepresentation cs.longestElement v = -v := by
    intro hneg
    have hmem : cs.longestElement ∈ Subgroup.center (Equiv.Perm (Fin 3)) :=
      cs.longestElement_mem_center_iff.mpr hneg
    have htriv : ∀ σ : Equiv.Perm (Fin 3),
        (∀ τ : Equiv.Perm (Fin 3), τ * σ = σ * τ) → σ = 1 := by decide
    exact cs.longestElement_ne_one (htriv cs.longestElement (Subgroup.mem_center_iff.mp hmem))
  have hnot_norm : ¬ (cs.parabolic ({0} : Set (Fin 2))).Normal := by
    rw [cs.normal_parabolic_iff]
    intro h
    refine h 0 (Set.mem_singleton 0) 1 (by simp) ?_
    rw [CoxeterMatrix.graph_adj, TauCeti.coxeterMatrixA_eq_three (Or.inl (by decide))]
    decide
  exact ⟨inferInstance, inferInstance, inferInstance, CoxeterMatrix.isIrreducible_A_two,
    hnot_neg, cs.center_eq_bot_of_not_neg_id CoxeterMatrix.isIrreducible_A_two hnot_neg,
    hnot_norm⟩

/-- Irreducible finite order-two center witness (`B₂ = I₂(4)`): on
`(CoxeterMatrix.B 2).toCoxeterSystem`, the Coxeter matrix `CoxeterMatrix.B 2` on `Fin 2` is
irreducible, `(CoxeterMatrix.B 2).Group` is finite and nontrivial,
`cs.longestElement = (cs.simple 0 * cs.simple 1) ^ 2` acts as `-id`, and
`Subgroup.center (CoxeterMatrix.B 2).Group` is generated by `cs.longestElement` of cardinality
`2`. -/
theorem center_coxeterMatrixB_two_eq_zpowers_longestElement :
    let cs := (CoxeterMatrix.B 2).toCoxeterSystem
    Nontrivial (Fin 2) ∧
      Nontrivial (CoxeterMatrix.B 2).Group ∧
      Finite (CoxeterMatrix.B 2).Group ∧
      (CoxeterMatrix.B 2).IsIrreducible ∧
      cs.longestElement = (cs.simple 0 * cs.simple 1) ^ 2 ∧
      (∀ v, cs.geometricRepresentation cs.longestElement v = -v) ∧
      Subgroup.center (CoxeterMatrix.B 2).Group = Subgroup.zpowers cs.longestElement ∧
      Nat.card (Subgroup.center (CoxeterMatrix.B 2).Group) = 2 := by
  let cs := (CoxeterMatrix.B 2).toCoxeterSystem
  have hsq_neg : ∀ v, cs.geometricRepresentation ((cs.simple 0 * cs.simple 1) ^ 2) v = -v :=
    cs.forall_geometricRepresentation_eq_neg_iff_forall_single.mpr CoxeterMatrix.bTwo_sq_act_single
  have hw₀ : cs.longestElement = (cs.simple 0 * cs.simple 1) ^ 2 :=
    (cs.eq_longestElement_of_isLongest
      (cs.isLongest_of_forall_geometricRepresentation_eq_neg hsq_neg)).symm
  have hneg : ∀ v, cs.geometricRepresentation cs.longestElement v = -v := hw₀ ▸ hsq_neg
  exact ⟨inferInstance, inferInstance, inferInstance, CoxeterMatrix.isIrreducible_B_two, hw₀, hneg,
    cs.center_eq_zpowers_longestElement_of_neg_id CoxeterMatrix.isIrreducible_B_two hneg,
    cs.natCard_center_eq_two_of_neg_id CoxeterMatrix.isIrreducible_B_two hneg⟩

/-- Irreducible infinite centerless witness (`I₂(∞)`): on
`CoxeterMatrix.infiniteDihedral.toCoxeterSystem`, the Coxeter matrix is irreducible on `Fin 2`,
the group is infinite and nontrivial, and `Subgroup.center = ⊥`. -/
theorem center_infiniteDihedral_eq_bot :
    Nontrivial (Fin 2) ∧
      Nontrivial CoxeterMatrix.infiniteDihedral.Group ∧
      Infinite CoxeterMatrix.infiniteDihedral.Group ∧
      CoxeterMatrix.infiniteDihedral.IsIrreducible ∧
      Subgroup.center CoxeterMatrix.infiniteDihedral.Group = ⊥ :=
  ⟨inferInstance, inferInstance, inferInstance, CoxeterMatrix.isIrreducible_infiniteDihedral,
    CoxeterMatrix.infiniteDihedral.toCoxeterSystem.center_eq_bot_of_isIrreducible_of_infinite
      CoxeterMatrix.isIrreducible_infiniteDihedral⟩

/-- Reducible normal-parabolic witness (`I₂(2) = A₁ × A₁`): on
`(CoxeterMatrix.I 0).toCoxeterSystem`, the index type `Fin 2` and group `(CoxeterMatrix.I 0).Group`
are nontrivial, `CoxeterMatrix.I 0` is not irreducible, and the proper nontrivial parabolic
subgroup `cs.parabolic {0}` is normal in `W`. -/
theorem not_isIrreducible_coxeterMatrixI_zero_and_normal_parabolic :
    let cs := (CoxeterMatrix.I 0).toCoxeterSystem
    Nontrivial (Fin 2) ∧
      Nontrivial (CoxeterMatrix.I 0).Group ∧
      ¬ (CoxeterMatrix.I 0).IsIrreducible ∧
      (cs.parabolic ({0} : Set (Fin 2))).Normal := by
  let cs := (CoxeterMatrix.I 0).toCoxeterSystem
  have hnt : Nontrivial (CoxeterMatrix.I 0).Group := by
    refine ⟨cs.simple 0, 1, fun h ↦ ?_⟩
    have hlen := congrArg cs.length h
    rw [cs.length_simple, cs.length_one] at hlen
    exact one_ne_zero hlen
  have hno_adj : ∀ i ∈ ({0} : Set (Fin 2)), ∀ j ∉ ({0} : Set (Fin 2)),
      ¬ (CoxeterMatrix.I 0).graph.Adj i j := by
    rintro i rfl j hj hadj
    have hval : CoxeterMatrix.I 0 0 j = 2 := by
      fin_cases j
      · exact False.elim (hj (Set.mem_singleton 0))
      · decide
    exact ((CoxeterMatrix.I 0).graph_adj.mp hadj).2 hval
  have hnot_irred : ¬ (CoxeterMatrix.I 0).IsIrreducible := by
    rw [CoxeterMatrix.isIrreducible_iff_nonempty_and_forall_not_adj]
    rintro ⟨-, hsplit⟩
    rcases hsplit ({0} : Set (Fin 2)) hno_adj with hemp | huniv
    · exact Set.singleton_ne_empty (0 : Fin 2) hemp
    · have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := huniv ▸ Set.mem_univ 1
      simp at h1
  exact ⟨inferInstance, hnt, hnot_irred, cs.normal_parabolic_iff.mpr hno_adj⟩

end CoxeterSystem

end
