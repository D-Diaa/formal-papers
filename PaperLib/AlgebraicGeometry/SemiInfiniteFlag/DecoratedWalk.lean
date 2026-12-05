module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.Basic
public import PaperLib.LinearAlgebra.RootSystem.AlcovePath
public import PaperLib.LinearAlgebra.RootSystem.QuantumBruhat
public import TauCeti.LinearAlgebra.RootSystem.LongestElement

/-!
# Decorated Quantum Walks for Alcove-Path Inverse $K$-Chevalley Sums

Develops the combinatorial theory of decorated quantum walks along arbitrary weight-space alcove
paths, building on `PaperLib.AlgebraicGeometry.SemiInfiniteFlag.Basic`:

1. Root negation `negRoot`, root sign `rootSign`, and Weyl-conjugation reflection identities.
2. Decorated quantum walks `IsDecoratedWalk` / `DecoratedWalk` (`decoratedWalkEquivSigma`), step
   sets `stepSet`, stay-simple sets `staySimpleSet`, and quantum-walk edge characterizations.
3. Walk statistics: `walkSign` (three equivalent formulas), `qwt` and `qwtCoroot` (with evenness
   `even_intPairing_qwt_qwtCoroot`), affine reflection sequence `rHat` (`rHat_apply_eq`), weight
   steps `wtStep` (`wtStep_eq`), final weight `walkWt`, and degrees `walkDeg'` and `walkDeg`.
4. Walk summands `walkTerm`, walk sums `walkSum`, bijection-and-involution cancellation lemmas on
   `SemiInfKGroup`, and type $A_2$ non-vacuity/non-tautology witnesses.

## Main declarations

* `RootPairing.SemiInfiniteFlag.negRoot`, `rootSign`, `mul_ofIdx_inv_weylGroupToPerm`,
  `mul_ofIdx_posRootAbs_inv`, `intPairing_coroot_eq_corootInt`
* `RootPairing.SemiInfiniteFlag.stepSet`, `staySimpleSet`, `IsDecoratedWalk`, `DecoratedWalk`,
  `decoratedWalkEquivSigma`
* `RootPairing.SemiInfiniteFlag.walkSign`, `walkSign_eq_step_pos`, `walkSign_eq_step_neg`,
  `qwtStep`, `qwtPrefix`, `qwt`, `qwtCorootStep`, `qwtCorootPrefix`, `qwtCoroot`,
  `even_intPairing_qwt_qwtCoroot`, `two_mul_halfQwtNorm_eq`
* `RootPairing.SemiInfiniteFlag.rHat`, `rHat_apply_eq`, `wtStep`, `wtStep_eq`, `walkWt`,
  `walkWt_eq_sum`, `walkDeg'`, `walkDeg`
* `RootPairing.SemiInfiniteFlag.walkTerm`, `walkSum`, `walkSum_nil`,
  `walkSum_eq_of_bij_and_involutions`, `walkSum_eq_of_bij_and_left_involution`
* Type $A_2$ witnesses: `exists_isQuantumWalk_typeA_two`, `exists_not_isQuantumWalk_typeA_two`,
  `exists_decoratedWalk_typeA_two`
-/

public section

namespace RootPairing.SemiInfiniteFlag


private lemma filter_lt_succ_of_mem {n k : ℕ} (hk : k < n) (s : Finset (Fin n))
    (hmem : (⟨k, hk⟩ : Fin n) ∈ s) :
    s.filter (fun u ↦ u.1 < k + 1) = insert ⟨k, hk⟩ (s.filter (fun u ↦ u.1 < k)) := by
  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
  refine ⟨fun ⟨hu, hlt⟩ ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt)).elim
    (fun h ↦ Or.inr ⟨hu, h⟩) Or.inl, fun h ↦ h.elim
    (fun heq ↦ ⟨(Fin.ext heq : u = ⟨k, hk⟩) ▸ hmem, by omega⟩) (fun ⟨hu, hlt⟩ ↦ ⟨hu, by omega⟩)⟩

/-! ### Root negation, signs, Weyl conjugation, and integer pairing -/

section RootHelpers

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Negation `-j` of a root index `j`, given by self-reflection `P.reflectionPerm j j`. -/
abbrev negRoot (j : ι) : ι := P.reflectionPerm j j

theorem root_negRoot (j : ι) : P.root (negRoot P j) = -P.root j := by
  rw [P.root_reflectionPerm, P.reflection_apply_self]

theorem coroot_negRoot (j : ι) : P.coroot (negRoot P j) = -P.coroot j := by
  rw [P.coroot_reflectionPerm, P.coreflection_apply_self]

theorem negRoot_negRoot (j : ι) : negRoot P (negRoot P j) = j :=
  P.reflectionPerm_reflectionPerm_self j

theorem isPos_negRoot_iff [CharZero R] (b : P.Base) (j : ι) :
    b.IsPos (negRoot P j) ↔ ¬ b.IsPos j := TauCeti.isPos_reflectionPerm_self_iff P b j

theorem posRootAbs_negRoot [CharZero R] (b : P.Base) (j : ι) :
    TauCeti.posRootAbs P b (negRoot P j) = TauCeti.posRootAbs P b j :=
  TauCeti.posRootAbs_reflectionPerm_self P b j

theorem weylGroupToPerm_negRoot (w : P.weylGroup) (j : ι) :
    P.weylGroupToPerm w (negRoot P j) = negRoot P (P.weylGroupToPerm w j) :=
  TauCeti.weylGroupToPerm_reflectionPerm_self P w j

theorem ofIdx_negRoot (j : ι) :
    RootPairing.weylGroup.ofIdx P (negRoot P j) = RootPairing.weylGroup.ofIdx P j := by
  have h := RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj P
    (RootPairing.weylGroup.ofIdx P j) j
  rw [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroup.ofIdx_inv_eq,
    mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one] at h; exact h

/-- Conjugation identity `u * s_{u⁻¹ γ} = s_γ * u` in the Weyl group. -/
theorem mul_ofIdx_inv_weylGroupToPerm (u : P.weylGroup) (γ : ι) :
    u * RootPairing.weylGroup.ofIdx P (P.weylGroupToPerm u⁻¹ γ) =
      RootPairing.weylGroup.ofIdx P γ * u := by
  have h := RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj P u⁻¹ γ
  rw [inv_inv] at h; rw [h]; group

/-- Positive-root conjugation identity `u * s_{|u⁻¹ γ|} = s_γ * u` in the Weyl group. -/
theorem mul_ofIdx_posRootAbs_inv [CharZero R] (b : P.Base) (u : P.weylGroup) (γ : ι) :
    u * RootPairing.weylGroup.ofIdx P (TauCeti.posRootAbs P b (P.weylGroupToPerm u⁻¹ γ)) =
      RootPairing.weylGroup.ofIdx P γ * u := by
  rw [TauCeti.ofIdx_posRootAbs, mul_ofIdx_inv_weylGroupToPerm]

/-- Applying `(s_γ u)⁻¹` to `γ` yields the negated root `-(u⁻¹ γ)`. -/
theorem weylGroupToPerm_inv_ofIdx_mul (u : P.weylGroup) (γ : ι) :
    P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P γ * u)⁻¹ γ =
      negRoot P (P.weylGroupToPerm u⁻¹ γ) := by
  rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroup.ofIdx_inv_eq,
    RootPairing.weylGroupToPerm_ofIdx_apply, weylGroupToPerm_negRoot]

/-- Sign of a root relative to a base `b`: `1` if positive, `-1` if negative. -/
noncomputable def rootSign [CharZero R] (b : P.Base) (γ : ι) : ℤ :=
  @ite ℤ (b.IsPos γ) (Classical.propDecidable _) 1 (-1)

lemma rootSign_def [CharZero R] (b : P.Base) (γ : ι) :
    rootSign P b γ = @ite ℤ (b.IsPos γ) (Classical.propDecidable _) 1 (-1) := (rfl)

@[simp, grind =] theorem rootSign_of_isPos [CharZero R] (b : P.Base) {γ : ι} (hγ : b.IsPos γ) :
    rootSign P b γ = 1 := by simp [rootSign_def, hγ]

@[simp, grind =] theorem rootSign_of_isNeg [CharZero R] (b : P.Base) {γ : ι} (hγ : ¬ b.IsPos γ) :
    rootSign P b γ = -1 := by simp [rootSign_def, hγ]

@[simp] theorem rootSign_negRoot [CharZero R] (b : P.Base) (γ : ι) :
    rootSign P b (negRoot P γ) = -rootSign P b γ := by
  by_cases hγ : b.IsPos γ
  · rw [rootSign_of_isPos P b hγ,
      rootSign_of_isNeg P b ((isPos_negRoot_iff P b γ).not.mpr (not_not.mpr hγ))]
  · rw [rootSign_of_isNeg P b hγ,
      rootSign_of_isPos P b ((isPos_negRoot_iff P b γ).mpr hγ), neg_neg]

@[simp] theorem rootSign_mul_self [CharZero R] (b : P.Base) (γ : ι) :
    rootSign P b γ * rootSign P b γ = 1 := by by_cases hγ : b.IsPos γ <;> simp [hγ]

theorem rootSign_smul_root [CharZero R] (b : P.Base) (γ : ι) :
    rootSign P b γ • P.root γ = P.root (TauCeti.posRootAbs P b γ) := by
  by_cases hγ : b.IsPos γ <;> simp [hγ, TauCeti.posRootAbs_of_isNeg]

theorem rootSign_smul_coroot [CharZero R] (b : P.Base) (γ : ι) :
    rootSign P b γ • P.coroot γ = P.coroot (TauCeti.posRootAbs P b γ) := by
  by_cases hγ : b.IsPos γ <;> simp [hγ, TauCeti.posRootAbs_of_isNeg]

section IntPairingCharZero
variable [CharZero R]

theorem intPairing_coroot_eq_corootInt {x : M} (hx : x ∈ P.weightLattice) (j : ι) :
    intPairing P x (P.coroot j) = AlcovePath.corootInt P j x :=
  intPairing_eq_of_eq P (AlcovePath.cast_corootInt P hx)

private lemma intPairing_sum_left {α : Type*} (s : Finset α) (f : α → M)
    (hf : ∀ a ∈ s, f a ∈ P.weightLattice) {y : N} (hy : y ∈ P.corootSpan ℤ) :
    intPairing P (∑ a ∈ s, f a) y = ∑ a ∈ s, intPairing P (f a) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      intPairing_add_left P (hf a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)) hy,
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)]

private lemma intPairing_sum_right {α : Type*} (s : Finset α) {x : M} (hx : x ∈ P.weightLattice)
    (g : α → N) (hg : ∀ a ∈ s, g a ∈ P.corootSpan ℤ) :
    intPairing P x (∑ a ∈ s, g a) = ∑ a ∈ s, intPairing P x (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      intPairing_add_right P hx (hg a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)),
      ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)]

end IntPairingCharZero

/-- The step set `T(w) := {t | w_t ≠ w_{t-1}}` of indices where the walk moves. -/
noncomputable def stepSet (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) :
    Finset (Fin Γ.length) :=
  @Finset.filter _ (fun t : Fin Γ.length ↦ ws t.succ ≠ ws t.castSucc)
    (Classical.decPred _) Finset.univ

lemma stepSet_def (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) :
    stepSet P Γ ws = @Finset.filter _ (fun t : Fin Γ.length ↦ ws t.succ ≠ ws t.castSucc)
      (Classical.decPred _) Finset.univ := (rfl)

@[simp, grind =] theorem mem_stepSet {Γ : List ι} {ws : Fin (Γ.length + 1) → P.weylGroup}
    {t : Fin Γ.length} : t ∈ stepSet P Γ ws ↔ ws t.succ ≠ ws t.castSucc := by simp [stepSet_def]

/-- The stay-simple set `S(w) := {t | w_t = w_{t-1} ∧ -w_t⁻¹ γ_t ∈ b.support}`. -/
noncomputable def staySimpleSet (b : P.Base) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) : Finset (Fin Γ.length) :=
  @Finset.filter _ (fun t : Fin Γ.length ↦
    ws t.succ = ws t.castSucc ∧ negRoot P (P.weylGroupToPerm (ws t.succ)⁻¹ Γ[t]) ∈ b.support)
    (Classical.decPred _) Finset.univ

lemma staySimpleSet_def (b : P.Base) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) :
    staySimpleSet P b Γ ws = @Finset.filter _ (fun t : Fin Γ.length ↦
      ws t.succ = ws t.castSucc ∧ negRoot P (P.weylGroupToPerm (ws t.succ)⁻¹ Γ[t]) ∈ b.support)
      (Classical.decPred _) Finset.univ := (rfl)

@[simp, grind =] theorem mem_staySimpleSet (b : P.Base) {Γ : List ι}
    {ws : Fin (Γ.length + 1) → P.weylGroup} {t : Fin Γ.length} :
    t ∈ staySimpleSet P b Γ ws ↔
      ws t.succ = ws t.castSucc ∧ negRoot P (P.weylGroupToPerm (ws t.succ)⁻¹ Γ[t]) ∈ b.support := by
  simp only [staySimpleSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

theorem disjoint_stepSet_staySimpleSet (b : P.Base) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) :
    Disjoint (stepSet P Γ ws) (staySimpleSet P b Γ ws) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_stepSet P).mp h1 ((mem_staySimpleSet P b).mp h2).1

end RootHelpers

/-! ### Quantum walks, decorated walks, signs, and quantum weights -/

section QuantumWalks

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Along a quantum walk, `t ∈ T(w)` if and only if `w_t = s_{γ_t} w_{t-1}`. -/
theorem mem_stepSet_iff_eq_ofIdx_mul {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws) {t : Fin Γ.length} :
    t ∈ stepSet P Γ ws ↔ ws t.succ = RootPairing.weylGroup.ofIdx P Γ[t] * ws t.castSucc := by
  rw [mem_stepSet]
  refine ⟨fun hne ↦ ((hws.2 t).resolve_left hne).1, fun heq hsame ↦ ?_⟩
  exact RootPairing.weylGroup.ofIdx_ne_one P Γ[t]
    (mul_right_cancel (b := ws t.castSucc) (by rw [← heq, hsame, one_mul]))

theorem downStepSet_subset_stepSet (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) :
    downStepSet P b Γ ws ⊆ stepSet P Γ ws := fun t ht ↦ by
  rw [mem_downStepSet] at ht; rw [mem_stepSet]; intro h; rw [h] at ht; exact lt_irrefl _ ht

/-- Along a quantum walk, `t ∈ T^-(w)` iff step `t` traverses a quantum edge in $\mathrm{QBG}(W)$.
-/
theorem mem_downStepSet_iff_isQuantumEdge {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws) {t : Fin Γ.length} :
    t ∈ downStepSet P b Γ ws ↔
      ws t.succ = RootPairing.weylGroup.ofIdx P Γ[t] * ws t.castSucc ∧
        TauCeti.IsQuantumEdge P b (ws t.castSucc)
          (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t])) := by
  rw [mem_downStepSet]
  refine ⟨fun hlt ↦ ?_, fun ⟨heq, hq⟩ ↦ by
    have hlt := hq.length_lt; rwa [mul_ofIdx_posRootAbs_inv, ← heq] at hlt⟩
  have hne : ws t.succ ≠ ws t.castSucc := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨heq, hqbg⟩ := (hws.2 t).resolve_left hne
  refine ⟨heq, ((TauCeti.qbgEdge_iff P b _ _).mp hqbg).resolve_left fun hbr ↦ ?_⟩
  have hlen := hbr.length_eq; rw [mul_ofIdx_posRootAbs_inv, ← heq] at hlen; omega

/-- Along a quantum walk, `t ∈ T(w) \ T^-(w)` iff step `t` traverses a Bruhat edge in
$\mathrm{QBG}(W)$. -/
theorem mem_stepSet_sdiff_downStepSet_iff_isBruhatEdge {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws) {t : Fin Γ.length} :
    t ∈ stepSet P Γ ws \ downStepSet P b Γ ws ↔
      ws t.succ = RootPairing.weylGroup.ofIdx P Γ[t] * ws t.castSucc ∧
        TauCeti.IsBruhatEdge P b (ws t.castSucc)
          (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t])) := by
  rw [Finset.mem_sdiff, mem_stepSet_iff_eq_ofIdx_mul P b hws,
    mem_downStepSet_iff_isQuantumEdge P b hws]
  refine ⟨fun ⟨heq, hnq⟩ ↦ ?_, fun ⟨heq, hbr⟩ ↦
    ⟨heq, fun ⟨_, hq⟩ ↦ TauCeti.not_isQuantumEdge_of_isBruhatEdge P b hbr hq⟩⟩
  have hne := (mem_stepSet P).mp ((mem_stepSet_iff_eq_ofIdx_mul P b hws).mpr heq)
  exact ⟨heq, ((TauCeti.qbgEdge_iff P b _ _).mp ((hws.2 t).resolve_left hne).2).resolve_right
    fun hq ↦ hnq ⟨heq, hq⟩⟩

theorem disjoint_downStepSet_staySimpleSet (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) :
    Disjoint (downStepSet P b Γ ws) (staySimpleSet P b Γ ws) :=
  (disjoint_stepSet_staySimpleSet P b Γ ws).mono_left (downStepSet_subset_stepSet P b Γ ws)

/-- A pair `(ws, bb)` is a **decorated quantum walk** along `Γ` starting at `w` if `ws` is a
quantum walk and `bb` vanishes outside `staySimpleSet P b Γ ws`. -/
def IsDecoratedWalk (Γ : List ι) (w : P.weylGroup)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) : Prop :=
  IsQuantumWalk P b Γ w ws ∧ ∀ t : Fin Γ.length, t ∉ staySimpleSet P b Γ ws → bb t = false

lemma isDecoratedWalk_def (Γ : List ι) (w : P.weylGroup) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) : IsDecoratedWalk P b Γ w ws bb =
      (IsQuantumWalk P b Γ w ws ∧ ∀ t : Fin Γ.length, t ∉ staySimpleSet P b Γ ws → bb t = false) :=
  (rfl)

@[simp, grind =] theorem isDecoratedWalk_iff (Γ : List ι) (w : P.weylGroup)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) :
    IsDecoratedWalk P b Γ w ws bb ↔
      IsQuantumWalk P b Γ w ws ∧ ∀ t : Fin Γ.length, t ∉ staySimpleSet P b Γ ws → bb t = false :=
  Iff.rfl

/-- The subtype `\widetilde{QW}_{λ, w}(Γ)` of decorated quantum walks along `Γ` starting at `w`. -/
abbrev DecoratedWalk (Γ : List ι) (w : P.weylGroup) :=
  { d : (Fin (Γ.length + 1) → P.weylGroup) × (Fin Γ.length → Bool) //
      IsDecoratedWalk P b Γ w d.1 d.2 }

/-- Canonical equivalence identifying `DecoratedWalk P b Γ w` with the dependent pair of a quantum
walk `ws` and a Boolean map `S(ws) → Bool`. -/
noncomputable def decoratedWalkEquivSigma (Γ : List ι) (w : P.weylGroup) :
    DecoratedWalk P b Γ w ≃
      (ws : QuantumWalk P b Γ w) × ({t : Fin Γ.length // t ∈ staySimpleSet P b Γ ws.1} → Bool) where
  toFun d := ⟨⟨d.1.1, ((isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2).1⟩, fun t ↦ d.1.2 t.1⟩
  invFun p :=
    ⟨(p.1.1, fun t ↦ @dite Bool (t ∈ staySimpleSet P b Γ p.1.1) (Classical.propDecidable _)
      (fun h ↦ p.2 ⟨t, h⟩) (fun _ ↦ false)),
      (isDecoratedWalk_iff P b Γ w _ _).mpr ⟨p.1.2, fun _ ht ↦ dite_eq_right ht⟩⟩
  left_inv d := Subtype.ext (Prod.ext rfl (funext fun t ↦ by
    dsimp only
    by_cases ht : t ∈ staySimpleSet P b Γ d.1.1
    · exact dite_eq_left ht
    · rw [dite_eq_right ht, ((isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2).2 t ht]))
  right_inv p := Sigma.ext rfl (heq_of_eq (funext fun t ↦ dite_eq_left t.2))

@[simp] theorem decoratedWalkEquivSigma_apply_fst (Γ : List ι) (w : P.weylGroup)
    (d : DecoratedWalk P b Γ w) : (decoratedWalkEquivSigma P b Γ w d).1.1 = d.1.1 := (rfl)

@[simp] theorem decoratedWalkEquivSigma_apply_snd (Γ : List ι) (w : P.weylGroup)
    (d : DecoratedWalk P b Γ w)
    (t : {t : Fin Γ.length // t ∈ staySimpleSet P b Γ (decoratedWalkEquivSigma P b Γ w d).1.1}) :
    (decoratedWalkEquivSigma P b Γ w d).2 t = d.1.2 t.1 := (rfl)

/-- Every root system has finitely many decorated quantum walks along any fixed root sequence. -/
noncomputable instance instFintypeDecoratedWalk [P.IsRootSystem] (Γ : List ι) (w : P.weylGroup) :
    Fintype (DecoratedWalk P b Γ w) :=
  let _ := RootPairing.finite_weylGroup P
  Fintype.ofFinite _

section WalkStats

variable (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool)

/-- Sign `(-1)^{(w, b)} ∈ {±1}` of a decorated walk. -/
noncomputable def walkSign : ℤ :=
  (∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
      ¬ b.IsPos Γ[t] ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.succ) <
        (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc))
      (Classical.decPred _) Finset.univ, (-1 : ℤ)) *
  (∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
      b.IsPos Γ[t] ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc) <
        (TauCeti.weylCoxeterSystem P b).length (ws t.succ))
      (Classical.decPred _) Finset.univ, (-1 : ℤ)) *
  (∏ t ∈ staySimpleSet P b Γ ws, if bb t then (-1 : ℤ) else 1)

lemma walkSign_def : walkSign P b Γ ws bb =
    (∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
        ¬ b.IsPos Γ[t] ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.succ) <
          (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc))
        (Classical.decPred _) Finset.univ, (-1 : ℤ)) *
    (∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
        b.IsPos Γ[t] ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc) <
          (TauCeti.weylCoxeterSystem P b).length (ws t.succ))
        (Classical.decPred _) Finset.univ, (-1 : ℤ)) *
    (∏ t ∈ staySimpleSet P b Γ ws, if bb t then (-1 : ℤ) else 1) := (rfl)

@[simp] theorem walkSign_mul_self : walkSign P b Γ ws bb * walkSign P b Γ ws bb = 1 := by
  have hsq : ∀ (s : Finset (Fin Γ.length)) (f : Fin Γ.length → ℤ),
      (∀ t ∈ s, f t * f t = 1) → (∏ t ∈ s, f t) * (∏ t ∈ s, f t) = 1 := fun s f hf ↦ by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one hf
  rw [walkSign_def]
  set p1 := ∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
    ¬ b.IsPos Γ[t] ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.succ) <
      (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc)) (Classical.decPred _) Finset.univ,
    (-1 : ℤ)
  set p2 := ∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
    b.IsPos Γ[t] ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc) <
      (TauCeti.weylCoxeterSystem P b).length (ws t.succ)) (Classical.decPred _) Finset.univ,
    (-1 : ℤ)
  set p3 := ∏ t ∈ staySimpleSet P b Γ ws, if bb t then (-1 : ℤ) else 1
  have h1 : p1 * p1 = 1 := hsq _ _ fun _ _ ↦ by norm_num
  have h2 : p2 * p2 = 1 := hsq _ _ fun _ _ ↦ by norm_num
  have h3 : p3 * p3 = 1 := hsq _ _ fun t _ ↦ by cases bb t <;> norm_num
  calc (p1 * p2 * p3) * (p1 * p2 * p3) = (p1 * p1) * (p2 * p2) * (p3 * p3) := by ring
    _ = 1 := by rw [h1, h2, h3]; ring

theorem walkSign_sq : walkSign P b Γ ws bb ^ 2 = 1 := by rw [sq, walkSign_mul_self]

theorem walkSign_eq_one_or_neg_one : walkSign P b Γ ws bb = 1 ∨ walkSign P b Γ ws bb = -1 :=
  sq_eq_one_iff.mp (walkSign_sq P b Γ ws bb)

/-- First equivalent formula for `walkSign`: factors over `t ∈ T(w)` with `w_{t-1}⁻¹ γ_t ∈ Δ⁺`. -/
theorem walkSign_eq_step_pos {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    (bb : Fin Γ.length → Bool) :
    walkSign P b Γ ws bb =
      (∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
          b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))
          (Classical.decPred _) (stepSet P Γ ws), (-1 : ℤ)) *
      (∏ t ∈ staySimpleSet P b Γ ws, if bb t then (-1 : ℤ) else 1) := by
  rw [walkSign_def]; congr 1
  set A := @Finset.filter _ (fun t : Fin Γ.length ↦
    ¬ b.IsPos Γ[t] ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.succ) <
      (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc)) (Classical.decPred _) Finset.univ
  set B := @Finset.filter _ (fun t : Fin Γ.length ↦
    b.IsPos Γ[t] ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc) <
      (TauCeti.weylCoxeterSystem P b).length (ws t.succ)) (Classical.decPred _) Finset.univ
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun t hA hB ↦ by
    simp only [A, B, Finset.mem_filter] at hA hB; exact hA.2.1 hB.2.1
  have hcancel : ∀ t : Fin Γ.length,
      P.weylGroupToPerm (ws t.castSucc) (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) = Γ[t] :=
    fun t ↦ by rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hunion : A ∪ B = @Finset.filter _ (fun t : Fin Γ.length ↦
      b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))
      (Classical.decPred _) (stepSet P Γ ws) := by
    ext t; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hneg, hlt⟩ | ⟨hpos, hlt⟩)
      · have ht : t ∈ stepSet P Γ ws := (mem_stepSet P).mpr fun h ↦ by
          rw [h] at hlt; exact lt_irrefl _ hlt
        rw [(mem_stepSet_iff_eq_ofIdx_mul P b hws).mp ht, ← mul_ofIdx_inv_weylGroupToPerm,
          TauCeti.length_mul_ofIdx_lt_length_iff, hcancel] at hlt
        exact ⟨ht, not_not.mp (hlt.not.mp hneg)⟩
      · have ht : t ∈ stepSet P Γ ws := (mem_stepSet P).mpr fun h ↦ by
          rw [h] at hlt; exact lt_irrefl _ hlt
        rw [(mem_stepSet_iff_eq_ofIdx_mul P b hws).mp ht, ← mul_ofIdx_inv_weylGroupToPerm,
          TauCeti.length_lt_length_mul_ofIdx_iff, hcancel] at hlt
        exact ⟨ht, hlt.mp hpos⟩
    · rintro ⟨ht, hpos⟩
      have heq := (mem_stepSet_iff_eq_ofIdx_mul P b hws).mp ht
      by_cases hγ : b.IsPos Γ[t]
      · refine Or.inr ⟨hγ, ?_⟩
        rw [heq, ← mul_ofIdx_inv_weylGroupToPerm, TauCeti.length_lt_length_mul_ofIdx_iff, hcancel]
        exact ⟨fun _ ↦ hpos, fun _ ↦ hγ⟩
      · refine Or.inl ⟨hγ, ?_⟩
        rw [heq, ← mul_ofIdx_inv_weylGroupToPerm, TauCeti.length_mul_ofIdx_lt_length_iff, hcancel]
        exact ⟨fun h ↦ absurd h hγ, fun h ↦ absurd hpos h⟩
  rw [← Finset.prod_union hdisj, hunion]

/-- Second equivalent formula for `walkSign`: factors over `t ∈ T(w)` with `w_t⁻¹ γ_t ∈ Δ⁻`. -/
theorem walkSign_eq_step_neg {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    (bb : Fin Γ.length → Bool) :
    walkSign P b Γ ws bb =
      (∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
          ¬ b.IsPos (P.weylGroupToPerm (ws t.succ)⁻¹ Γ[t]))
          (Classical.decPred _) (stepSet P Γ ws), (-1 : ℤ)) *
      (∏ t ∈ staySimpleSet P b Γ ws, if bb t then (-1 : ℤ) else 1) := by
  rw [walkSign_eq_step_pos P b hws bb]; congr 1
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext t; simp only [Finset.mem_filter]
  refine and_congr_right fun ht ↦ ?_
  rw [(mem_stepSet_iff_eq_ofIdx_mul P b hws).mp ht, weylGroupToPerm_inv_ofIdx_mul,
    isPos_negRoot_iff, not_not]

/-- Single-step contribution to the quantum weight `qwt`. -/
noncomputable def qwtStep (u : Fin Γ.length) : M :=
  @ite M (u ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
    (P.root (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u])))
    (@ite M (u ∈ staySimpleSet P b Γ ws ∧ bb u = true) (Classical.propDecidable _)
      (P.root (negRoot P (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u]))) 0)

lemma qwtStep_def (u : Fin Γ.length) : qwtStep P b Γ ws bb u =
    @ite M (u ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
      (P.root (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u])))
      (@ite M (u ∈ staySimpleSet P b Γ ws ∧ bb u = true) (Classical.propDecidable _)
        (P.root (negRoot P (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u]))) 0) := (rfl)

theorem qwtStep_mem_rootSpan (u : Fin Γ.length) : qwtStep P b Γ ws bb u ∈ P.rootSpan ℤ := by
  rw [qwtStep_def]; split_ifs
  · exact Submodule.subset_span ⟨_, rfl⟩
  · exact Submodule.subset_span ⟨_, rfl⟩
  · exact zero_mem _

/-- Partial quantum weight `qwt_k(w, b)` summed over steps `u < k`. -/
noncomputable def qwtPrefix (k : ℕ) : M :=
  ∑ u ∈ (Finset.univ : Finset (Fin Γ.length)).filter (fun u ↦ u.1 < k), qwtStep P b Γ ws bb u

lemma qwtPrefix_def (k : ℕ) : qwtPrefix P b Γ ws bb k =
    ∑ u ∈ (Finset.univ : Finset (Fin Γ.length)).filter (fun u ↦ u.1 < k),
      qwtStep P b Γ ws bb u := (rfl)

@[simp] theorem qwtPrefix_zero : qwtPrefix P b Γ ws bb 0 = 0 := by simp [qwtPrefix_def]

theorem qwtPrefix_succ {k : ℕ} (hk : k < Γ.length) :
    qwtPrefix P b Γ ws bb (k + 1) = qwtPrefix P b Γ ws bb k + qwtStep P b Γ ws bb ⟨k, hk⟩ := by
  rw [qwtPrefix_def, qwtPrefix_def, filter_lt_succ_of_mem hk Finset.univ (Finset.mem_univ _),
    Finset.sum_insert (by simp), add_comm]

theorem qwtPrefix_mem_rootSpan (k : ℕ) : qwtPrefix P b Γ ws bb k ∈ P.rootSpan ℤ :=
  Submodule.sum_mem _ fun u _ ↦ qwtStep_mem_rootSpan P b Γ ws bb u

/-- Total quantum weight `qwt(w, b) := qwt_m(w, b)`. -/
noncomputable def qwt : M := qwtPrefix P b Γ ws bb Γ.length

lemma qwt_def : qwt P b Γ ws bb = qwtPrefix P b Γ ws bb Γ.length := (rfl)

theorem qwt_eq_sum : qwt P b Γ ws bb = ∑ u : Fin Γ.length, qwtStep P b Γ ws bb u := by
  rw [qwt_def, qwtPrefix_def]; congr 1; ext u; simp

theorem qwt_mem_rootSpan : qwt P b Γ ws bb ∈ P.rootSpan ℤ :=
  qwtPrefix_mem_rootSpan P b Γ ws bb Γ.length

theorem qwt_mem_weightLattice : qwt P b Γ ws bb ∈ P.weightLattice :=
  P.rootSpan_le_weightLattice (qwt_mem_rootSpan P b Γ ws bb)

/-- Single-step contribution to the quantum coweight `qwt^∨`. -/
noncomputable def qwtCorootStep (u : Fin Γ.length) : N :=
  @ite N (u ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
    (P.coroot (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u])))
    (@ite N (u ∈ staySimpleSet P b Γ ws ∧ bb u = true) (Classical.propDecidable _)
      (P.coroot (negRoot P (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u]))) 0)

lemma qwtCorootStep_def (u : Fin Γ.length) : qwtCorootStep P b Γ ws bb u =
    @ite N (u ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
      (P.coroot (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u])))
      (@ite N (u ∈ staySimpleSet P b Γ ws ∧ bb u = true) (Classical.propDecidable _)
        (P.coroot (negRoot P (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u]))) 0) := (rfl)

theorem qwtCorootStep_mem_corootSpan (u : Fin Γ.length) :
    qwtCorootStep P b Γ ws bb u ∈ P.corootSpan ℤ := by
  rw [qwtCorootStep_def]; split_ifs
  · exact Submodule.subset_span ⟨_, rfl⟩
  · exact Submodule.subset_span ⟨_, rfl⟩
  · exact zero_mem _

/-- Partial quantum coweight `qwt_k^∨(w, b)` summed over steps `u < k`. -/
noncomputable def qwtCorootPrefix (k : ℕ) : N :=
  ∑ u ∈ (Finset.univ : Finset (Fin Γ.length)).filter (fun u ↦ u.1 < k),
    qwtCorootStep P b Γ ws bb u

lemma qwtCorootPrefix_def (k : ℕ) : qwtCorootPrefix P b Γ ws bb k =
    ∑ u ∈ (Finset.univ : Finset (Fin Γ.length)).filter (fun u ↦ u.1 < k),
      qwtCorootStep P b Γ ws bb u := (rfl)

@[simp] theorem qwtCorootPrefix_zero : qwtCorootPrefix P b Γ ws bb 0 = 0 := by
  simp [qwtCorootPrefix_def]

theorem qwtCorootPrefix_succ {k : ℕ} (hk : k < Γ.length) :
    qwtCorootPrefix P b Γ ws bb (k + 1) =
      qwtCorootPrefix P b Γ ws bb k + qwtCorootStep P b Γ ws bb ⟨k, hk⟩ := by
  rw [qwtCorootPrefix_def, qwtCorootPrefix_def,
    filter_lt_succ_of_mem hk Finset.univ (Finset.mem_univ _), Finset.sum_insert (by simp), add_comm]

theorem qwtCorootPrefix_mem_corootSpan (k : ℕ) : qwtCorootPrefix P b Γ ws bb k ∈ P.corootSpan ℤ :=
  Submodule.sum_mem _ fun u _ ↦ qwtCorootStep_mem_corootSpan P b Γ ws bb u

/-- Total quantum coweight `qwt^∨(w, b) := qwt_m^∨(w, b)`. -/
noncomputable def qwtCoroot : N := qwtCorootPrefix P b Γ ws bb Γ.length

lemma qwtCoroot_def : qwtCoroot P b Γ ws bb = qwtCorootPrefix P b Γ ws bb Γ.length := (rfl)

theorem qwtCoroot_eq_sum :
    qwtCoroot P b Γ ws bb = ∑ u : Fin Γ.length, qwtCorootStep P b Γ ws bb u := by
  rw [qwtCoroot_def, qwtCorootPrefix_def]; congr 1; ext u; simp

theorem qwtCoroot_mem_corootSpan : qwtCoroot P b Γ ws bb ∈ P.corootSpan ℤ :=
  qwtCorootPrefix_mem_corootSpan P b Γ ws bb Γ.length

private lemma intPairing_qwtStep_comm (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (u v : Fin Γ.length) :
    intPairing P (qwtStep P b Γ ws bb u) (qwtCorootStep P b Γ ws bb v) =
      intPairing P (qwtStep P b Γ ws bb v) (qwtCorootStep P b Γ ws bb u) := by
  rw [qwtStep_def, qwtStep_def, qwtCorootStep_def, qwtCorootStep_def]
  split_ifs <;> simp only [intPairing_root_coroot, intPairing_zero_left, intPairing_zero_right,
    hcomm]

private lemma even_intPairing_qwtStep_self (u : Fin Γ.length) :
    2 ∣ intPairing P (qwtStep P b Γ ws bb u) (qwtCorootStep P b Γ ws bb u) := by
  rw [qwtStep_def, qwtCorootStep_def]
  split_ifs <;> simp only [intPairing_root_coroot, P.pairingIn_same, intPairing_zero_left,
    dvd_refl, dvd_zero]

/-- **Evenness of the quantum-weight norm**: for symmetric Cartan pairings,
`⟨qwt(w, b), qwt^∨(w, b)⟩` is an even integer. -/
theorem even_intPairing_qwt_qwtCoroot (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) :
    2 ∣ intPairing P (qwt P b Γ ws bb) (qwtCoroot P b Γ ws bb) := by
  rw [qwt_eq_sum, qwtCoroot_eq_sum]
  suffices ∀ s : Finset (Fin Γ.length),
      2 ∣ intPairing P (∑ u ∈ s, qwtStep P b Γ ws bb u)
        (∑ u ∈ s, qwtCorootStep P b Γ ws bb u) from this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hM : ∀ u, qwtStep P b Γ ws bb u ∈ P.weightLattice := fun u ↦
      P.rootSpan_le_weightLattice (qwtStep_mem_rootSpan P b Γ ws bb u)
    have hN : ∀ u, qwtCorootStep P b Γ ws bb u ∈ P.corootSpan ℤ :=
      qwtCorootStep_mem_corootSpan P b Γ ws bb
    have hsM : (∑ u ∈ s, qwtStep P b Γ ws bb u) ∈ P.weightLattice :=
      Submodule.sum_mem _ fun u _ ↦ hM u
    have hsN : (∑ u ∈ s, qwtCorootStep P b Γ ws bb u) ∈ P.corootSpan ℤ :=
      Submodule.sum_mem _ fun u _ ↦ hN u
    rw [intPairing_add_left P (hM a) hsM (add_mem (hN a) hsN),
      intPairing_add_right P (hM a) (hN a) hsN, intPairing_add_right P hsM (hN a) hsN,
      intPairing_sum_right P s (hM a) _ (fun u _ ↦ hN u),
      intPairing_sum_left P s _ (fun u _ ↦ hM u) (hN a)]
    have hcross : ∑ u ∈ s, intPairing P (qwtStep P b Γ ws bb a) (qwtCorootStep P b Γ ws bb u) =
        ∑ u ∈ s, intPairing P (qwtStep P b Γ ws bb u) (qwtCorootStep P b Γ ws bb a) :=
      Finset.sum_congr rfl fun u _ ↦ intPairing_qwtStep_comm P b Γ ws bb hcomm a u
    rw [hcross]
    obtain ⟨k₁, hk₁⟩ := even_intPairing_qwtStep_self P b Γ ws bb a; obtain ⟨k₂, hk₂⟩ := ih
    exact ⟨k₁ + ∑ u ∈ s, intPairing P (qwtStep P b Γ ws bb u) (qwtCorootStep P b Γ ws bb a) + k₂,
      by linarith⟩

/-- Exact division `2 * (⟨qwt, qwt^∨⟩ / 2) = ⟨qwt, qwt^∨⟩` for symmetric Cartan pairings. -/
theorem two_mul_halfQwtNorm_eq (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) :
    2 * (intPairing P (qwt P b Γ ws bb) (qwtCoroot P b Γ ws bb) / 2) =
      intPairing P (qwt P b Γ ws bb) (qwtCoroot P b Γ ws bb) :=
  Int.mul_ediv_cancel' (even_intPairing_qwt_qwtCoroot P b Γ ws bb hcomm)

end WalkStats

end QuantumWalks

/-! ### Affine reflection sequence `rHat`, walk weight, and walk degree -/

section WalkWeightDegree

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι] (b : P.Base)

/-- The sequence of affine reflections `\hat{r}_k(w) ∈ M ≃ᵃ[R] M` attached to a walk `ws` along
`Γ`, starting at `w_0⁻¹` and multiplying on the right by `\hat{r}_{γ_t, l_t}` at each `t ∈ T(w)`. -/
noncomputable def rHat (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) : ℕ → (M ≃ᵃ[R] M)
  | 0 => (((ws 0)⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toAffineEquiv
  | k + 1 =>
    if hk : k < Γ.length then
      @ite _ (⟨k, hk⟩ ∈ stepSet P Γ ws) (Classical.propDecidable _)
        (rHat Γ ws k * AlcovePath.weightAffineRefl P Γ[k]
          ((AlcovePath.alcoveStepLevels P b Γ)[k]'(by simp [hk])))
        (rHat Γ ws k)
    else rHat Γ ws k

theorem rHat_zero (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) :
    rHat P b Γ ws 0 = (((ws 0)⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toAffineEquiv := (rfl)

@[simp] theorem rHat_zero_apply (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) (x : M) :
    rHat P b Γ ws 0 x = (ws 0)⁻¹ • x := (rfl)

theorem rHat_succ (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) {k : ℕ} (hk : k < Γ.length) :
    rHat P b Γ ws (k + 1) =
      @ite _ (⟨k, hk⟩ ∈ stepSet P Γ ws) (Classical.propDecidable _)
        (rHat P b Γ ws k * AlcovePath.weightAffineRefl P Γ[k]
          ((AlcovePath.alcoveStepLevels P b Γ)[k]'(by simp [hk])))
        (rHat P b Γ ws k) := by simp [rHat, hk]

/-- Weight step `\wt_t(w) := \hat{r}_t(w)(λ) - \hat{r}_{t-1}(w)(λ)` for `t : Fin Γ.length`. -/
noncomputable def wtStep (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (t : Fin Γ.length) : M := rHat P b Γ ws (t.1 + 1) lam - rHat P b Γ ws t.1 lam

lemma wtStep_def (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) (t : Fin Γ.length) :
    wtStep P b lam Γ ws t = rHat P b Γ ws (t.1 + 1) lam - rHat P b Γ ws t.1 lam := (rfl)

/-- Final walk weight `\wt(w) := \hat{r}_m(w)(λ)`. -/
noncomputable def walkWt (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) : M :=
  rHat P b Γ ws Γ.length lam

lemma walkWt_def (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) :
    walkWt P b lam Γ ws = rHat P b Γ ws Γ.length lam := (rfl)

/-- Telescoping expansion `\wt(w) = w_0⁻¹ λ + ∑_t \wt_t(w)`. -/
theorem walkWt_eq_sum (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) :
    walkWt P b lam Γ ws = (ws 0)⁻¹ • lam + ∑ t : Fin Γ.length, wtStep P b lam Γ ws t := by
  rw [walkWt_def]
  have htel : ∀ k : ℕ, k ≤ Γ.length →
      rHat P b Γ ws k lam = (ws 0)⁻¹ • lam +
        ∑ t ∈ (Finset.univ : Finset (Fin Γ.length)).filter (fun t ↦ t.1 < k),
          wtStep P b lam Γ ws t := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [rHat_zero_apply, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
    | succ k ih =>
      intro hk
      have hk' : k < Γ.length := Nat.lt_of_succ_le hk
      rw [filter_lt_succ_of_mem hk' Finset.univ (Finset.mem_univ _), Finset.sum_insert (by simp),
        wtStep_def, Fin.val_mk]
      have hprev := ih (Nat.le_of_lt hk')
      rw [← add_assoc, add_comm ((ws 0)⁻¹ • lam), add_assoc, ← hprev, sub_add_cancel]
  have hfull := htel Γ.length le_rfl
  rwa [show (Finset.univ : Finset (Fin Γ.length)).filter (fun t ↦ t.1 < Γ.length) = Finset.univ by
    ext t; simp] at hfull

section Reduced

variable [P.IsCrystallographic] [P.IsReduced]

/-- **Explicit expansion of `\hat{r}_k(w)(x)`**: for any quantum walk `ws` and `0 ≤ k ≤ m`,
`\hat{r}_k(w)(x) = w_k⁻¹ x + ∑_{t ∈ T(w), t < k} l_t • w_{t-1}⁻¹ γ_t`. -/
theorem rHat_apply_eq {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    {k : ℕ} (hk : k ≤ Γ.length) (x : M) :
    rHat P b Γ ws k x =
      (ws ⟨k, Nat.lt_succ_of_le hk⟩)⁻¹ • x +
        ∑ t ∈ (stepSet P Γ ws).filter (fun t ↦ t.1 < k),
          ((AlcovePath.alcoveStepLevels P b Γ)[t.1]'(by simp) : R) •
            P.root (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) := by
  induction k generalizing x with
  | zero =>
    simp only [rHat_zero_apply, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
    rfl
  | succ k ih =>
    have hk' : k < Γ.length := Nat.lt_of_succ_le hk
    rw [rHat_succ P b Γ ws hk']
    by_cases ht₀ : (⟨k, hk'⟩ : Fin Γ.length) ∈ stepSet P Γ ws
    · simp only [ht₀, ↓reduceIte]
      change rHat P b Γ ws k (AlcovePath.weightAffineRefl P Γ[k]
        ((AlcovePath.alcoveStepLevels P b Γ)[k]'(by simp [hk'])) x) = _
      rw [ih (Nat.le_of_lt hk'), AlcovePath.weightAffineRefl_apply, smul_add, smul_comm]
      have hinv : (ws ⟨k + 1, Nat.lt_succ_of_le hk⟩)⁻¹ =
          (ws ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩)⁻¹ *
            RootPairing.weylGroup.ofIdx P Γ[k] := by
        change (ws (⟨k, hk'⟩ : Fin Γ.length).succ)⁻¹ =
          (ws (⟨k, hk'⟩ : Fin Γ.length).castSucc)⁻¹ * RootPairing.weylGroup.ofIdx P Γ[k]
        rw [(mem_stepSet_iff_eq_ofIdx_mul P b hws).mp ht₀, mul_inv_rev,
          RootPairing.weylGroup.ofIdx_inv_eq, Fin.getElem_fin]
      have hrefl : (ws ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩)⁻¹ • P.reflection Γ[k] x =
          (ws ⟨k + 1, Nat.lt_succ_of_le hk⟩)⁻¹ • x := by rw [hinv, mul_smul]; rfl
      have hroot : (ws ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩)⁻¹ • P.root Γ[k] =
          P.root (P.weylGroupToPerm (ws (⟨k, hk'⟩ : Fin Γ.length).castSucc)⁻¹ Γ[k]) :=
        P.weylGroup_apply_root _ _
      rw [hrefl, hroot, filter_lt_succ_of_mem hk' (stepSet P Γ ws) ht₀,
        Finset.sum_insert (by simp)]
      simp only [Fin.getElem_fin]; abel
    · simp only [ht₀, ↓reduceIte, ih (Nat.le_of_lt hk')]
      have hsame : ws ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
          ws ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩ := by
        change ws (⟨k, hk'⟩ : Fin Γ.length).succ = ws (⟨k, hk'⟩ : Fin Γ.length).castSucc
        exact not_ne_iff.mp (mt (mem_stepSet P).mpr ht₀)
      have hset : (stepSet P Γ ws).filter (fun t ↦ t.1 < k + 1) =
          (stepSet P Γ ws).filter (fun t ↦ t.1 < k) := by
        ext t; simp only [Finset.mem_filter]
        refine and_congr_right fun ht ↦ ⟨fun hlt ↦ ?_, Nat.lt_succ_of_lt⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
        · exact h
        · exact absurd ((show (⟨k, hk'⟩ : Fin Γ.length) = t from Fin.ext h.symm) ▸ ht) ht₀
      rw [hsame, hset]

/-- **Step-weight identity**: along a quantum walk with `λ ∈ P.weightLattice`,
`\wt_t(w) = -l_t' • w_{t-1}⁻¹ γ_t` when `t ∈ T(w)`, and `0` otherwise. -/
theorem wtStep_eq {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    {lam : M} (hlam : lam ∈ P.weightLattice) (t : Fin Γ.length) :
    wtStep P b lam Γ ws t =
      @ite M (t ∈ stepSet P Γ ws) (Classical.propDecidable _)
        (-((AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) •
          P.root (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t])) 0 := by
  rw [wtStep_def]
  by_cases ht : t ∈ stepSet P Γ ws
  · simp only [ht, ↓reduceIte]
    rw [rHat_apply_eq P b hws (Nat.succ_le_of_lt t.2),
      rHat_apply_eq P b hws (Nat.le_of_lt t.2),
      filter_lt_succ_of_mem t.2 (stepSet P Γ ws) ht, Finset.sum_insert (by simp)]
    have hws_succ : (ws ⟨t.1 + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt t.2)⟩)⁻¹ • lam =
        (ws t.castSucc)⁻¹ • lam -
          P.coroot' Γ[t] lam • P.root (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) := by
      have h1 : (ws ⟨t.1 + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt t.2)⟩)⁻¹ =
          (ws t.castSucc)⁻¹ * RootPairing.weylGroup.ofIdx P Γ[t] := by
        change (ws t.succ)⁻¹ = _
        rw [(mem_stepSet_iff_eq_ofIdx_mul P b hws).mp ht, mul_inv_rev,
          RootPairing.weylGroup.ofIdx_inv_eq]
      rw [h1, mul_smul]
      change (ws t.castSucc)⁻¹ • P.reflection Γ[t] lam = _
      rw [P.reflection_apply, smul_sub, smul_comm, P.weylGroup_apply_root]
    have hcast := AlcovePath.cast_getElem_alcoveStepCoLevels P b hlam Γ (t := t.1) (by simp)
    rw [hws_succ, neg_smul, ← Int.cast_smul_eq_zsmul R, hcast, sub_smul]
    simp only [Fin.getElem_fin]; change _ - ((ws t.castSucc)⁻¹ • lam + _) = _; abel
  · simp only [ht, ↓reduceIte, rHat_succ P b Γ ws t.2, sub_self]

theorem wtStep_mem_rootSpan {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    {lam : M} (hlam : lam ∈ P.weightLattice) (t : Fin Γ.length) :
    wtStep P b lam Γ ws t ∈ P.rootSpan ℤ := by
  rw [wtStep_eq P b hws hlam t]; split_ifs
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · exact zero_mem _

theorem walkWt_mem_weightLattice {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    {lam : M} (hlam : lam ∈ P.weightLattice) : walkWt P b lam Γ ws ∈ P.weightLattice := by
  rw [walkWt_eq_sum]
  exact add_mem (P.weylGroup_smul_mem_weightLattice _ hlam)
    (Submodule.sum_mem _ fun t _ ↦
      P.rootSpan_le_weightLattice (wtStep_mem_rootSpan P b hws hlam t))

/-- Auxiliary degree `\deg'(w, b)` of a decorated walk along `Γ` relative to `λ`. -/
noncomputable def walkDeg' (lam : M) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) : ℤ :=
  (∑ t : Fin Γ.length,
    intPairing P (wtStep P b lam Γ ws t) (qwtCorootPrefix P b Γ ws bb (t.1 + 1))) -
  (∑ t ∈ downStepSet P b Γ ws,
    rootSign P b Γ[t] * (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) -
  (∑ t ∈ staySimpleSet P b Γ ws,
    if bb t then (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp) else 0)

lemma walkDeg'_def (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) : walkDeg' P b lam Γ ws bb =
      (∑ t : Fin Γ.length,
        intPairing P (wtStep P b lam Γ ws t) (qwtCorootPrefix P b Γ ws bb (t.1 + 1))) -
      (∑ t ∈ downStepSet P b Γ ws,
        rootSign P b Γ[t] * (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) -
      (∑ t ∈ staySimpleSet P b Γ ws,
        if bb t then (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp) else 0) := (rfl)

/-- Total $q$-degree `\deg(w, b) := \frac{1}{2}⟨\qwt(w, b), \qwt^∨(w, b)⟩ + \deg'(w, b)`. -/
noncomputable def walkDeg (lam : M) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) : ℤ :=
  intPairing P (qwt P b Γ ws bb) (qwtCoroot P b Γ ws bb) / 2 + walkDeg' P b lam Γ ws bb

lemma walkDeg_def (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) : walkDeg P b lam Γ ws bb =
      intPairing P (qwt P b Γ ws bb) (qwtCoroot P b Γ ws bb) / 2 + walkDeg' P b lam Γ ws bb := (rfl)

end Reduced

end WalkWeightDegree

/-! ### Cancellation helpers on `SemiInfKGroup` -/

section SemiInfK

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

private lemma eq_zero_of_eq_neg_semiInfKGroup {x : SemiInfKGroup P} (h : x = -x) : x = 0 := by
  refine Finsupp.ext fun p ↦ LaurentPolynomial.ext fun n ↦ ?_
  have h1 := congrArg (fun f : SemiInfKGroup P ↦ (f p).coeff n) h
  simp only [Finsupp.coe_neg, Pi.neg_apply, AddMonoidAlgebra.coeff_neg, Finsupp.coe_zero,
    Pi.zero_apply, AddMonoidAlgebra.coeff_zero] at h1 ⊢
  omega

private lemma sum_eq_zero_of_sign_reversing_involution {α : Type*} [Fintype α]
    (g : α → SemiInfKGroup P) (f : α → α) (hf : Function.Involutive f)
    (hneg : ∀ a, g (f a) = -g a) : ∑ a : α, g a = 0 := by
  refine eq_zero_of_eq_neg_semiInfKGroup P ?_
  calc ∑ a : α, g a = ∑ a : α, g (f a) := (Fintype.sum_equiv hf.toPerm _ _ fun _ ↦ rfl).symm
    _ = ∑ a : α, -g a := Finset.sum_congr rfl fun a _ ↦ hneg a
    _ = -∑ a : α, g a := Finset.sum_neg_distrib (f := g)

private lemma sum_filter_mem_eq_sum_subtype {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] (g : α → SemiInfKGroup P) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ S), g x = ∑ x : S, g x.1 :=
  Finset.sum_subtype (Finset.univ.filter fun x ↦ x ∈ S)
    (fun x ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) g

end SemiInfK

/-! ### Walk summands `walkTerm`, walk sums `walkSum`, and cancellation -/

section WalkSum

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

/-- Individual summand `\mathbf{G}(w, b)` in the inverse $K$-Chevalley formula. -/
noncomputable def walkTerm (lam : M) (hlam : lam ∈ P.weightLattice)
    (Γ : List ι) (w : P.weylGroup) (d : DecoratedWalk P b Γ w) : SemiInfKGroup P :=
  (LaurentPolynomial.C (walkSign P b Γ d.1.1 d.1.2) *
    LaurentPolynomial.T (walkDeg P b lam Γ d.1.1 d.1.2)) •
  schubertLineBundle P (walkEnd P d.1.1)
    ⟨qwtCoroot P b Γ d.1.1 d.1.2, qwtCoroot_mem_corootSpan P b Γ d.1.1 d.1.2⟩
    ⟨-(TauCeti.longestElement P b • walkWt P b lam Γ d.1.1) -
        TauCeti.longestElement P b • qwt P b Γ d.1.1 d.1.2,
      sub_mem (neg_mem (P.weylGroup_smul_mem_weightLattice _
        (walkWt_mem_weightLattice P b ((isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2).1 hlam)))
        (P.weylGroup_smul_mem_weightLattice _ (qwt_mem_weightLattice P b Γ d.1.1 d.1.2))⟩

omit [P.IsRootSystem] in
lemma walkTerm_def (lam : M) (hlam : lam ∈ P.weightLattice)
    (Γ : List ι) (w : P.weylGroup) (d : DecoratedWalk P b Γ w) :
    walkTerm P b lam hlam Γ w d =
      (LaurentPolynomial.C (walkSign P b Γ d.1.1 d.1.2) *
        LaurentPolynomial.T (walkDeg P b lam Γ d.1.1 d.1.2)) •
      schubertLineBundle P (walkEnd P d.1.1)
        ⟨qwtCoroot P b Γ d.1.1 d.1.2, qwtCoroot_mem_corootSpan P b Γ d.1.1 d.1.2⟩
        ⟨-(TauCeti.longestElement P b • walkWt P b lam Γ d.1.1) -
            TauCeti.longestElement P b • qwt P b Γ d.1.1 d.1.2,
          sub_mem (neg_mem (P.weylGroup_smul_mem_weightLattice _
            (walkWt_mem_weightLattice P b
              ((isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2).1 hlam)))
            (P.weylGroup_smul_mem_weightLattice _ (qwt_mem_weightLattice P b Γ d.1.1 d.1.2))⟩ :=
  (rfl)

/-- The decorated-walk sum `\mathbf{F}_{λ, w}(Γ)` in `SemiInfKGroup P`. -/
noncomputable def walkSum (lam : M) (hlam : lam ∈ P.weightLattice)
    (Γ : List ι) (w : P.weylGroup) : SemiInfKGroup P :=
  ∑ d : DecoratedWalk P b Γ w, walkTerm P b lam hlam Γ w d

lemma walkSum_def (lam : M) (hlam : lam ∈ P.weightLattice) (Γ : List ι) (w : P.weylGroup) :
    walkSum P b lam hlam Γ w = ∑ d : DecoratedWalk P b Γ w, walkTerm P b lam hlam Γ w d := (rfl)

/-- On the empty alcove path `[]` at weight `0`, `walkSum` evaluates to `schubertClass P w`. -/
@[simp] theorem walkSum_nil (w : P.weylGroup) :
    walkSum P b 0 (zero_mem P.weightLattice) [] w = schubertClass P w := by
  let d₀ : DecoratedWalk P b [] w :=
    ⟨(fun _ ↦ w, Fin.elim0), ⟨⟨rfl, fun t ↦ Fin.elim0 t⟩, fun t ↦ Fin.elim0 t⟩⟩
  have huniq : ∀ d : DecoratedWalk P b [] w, d = d₀ := fun d ↦
    Subtype.ext (Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i, d.2.1.1])
      (funext fun t ↦ Fin.elim0 t))
  rw [walkSum_def, Finset.sum_eq_single d₀ (fun d _ hd ↦ absurd (huniq d) hd)
    (fun h ↦ absurd (Finset.mem_univ d₀) h), walkTerm_def]
  have hsign : walkSign P b [] d₀.1.1 d₀.1.2 = 1 := by
    rw [walkSign_def]
    simp [Finset.prod_eq_one fun t _ ↦ Fin.elim0 t]
  have hqwt : qwt P b [] d₀.1.1 d₀.1.2 = 0 := qwtPrefix_zero P b [] d₀.1.1 d₀.1.2
  have hqwtC : qwtCoroot P b [] d₀.1.1 d₀.1.2 = 0 := qwtCorootPrefix_zero P b [] d₀.1.1 d₀.1.2
  have hdeg : walkDeg P b 0 [] d₀.1.1 d₀.1.2 = 0 := by
    rw [walkDeg_def, walkDeg'_def, hqwt, hqwtC]
    simp [Finset.sum_eq_zero fun t _ ↦ Fin.elim0 t]
  have hwt : walkWt P b 0 [] d₀.1.1 = 0 := by rw [walkWt_def]; simp [d₀]
  have hend : walkEnd P d₀.1.1 = w := (rfl)
  rw [hsign, hdeg, hend, map_one, LaurentPolynomial.T_zero, mul_one, one_smul, schubertClass_def]
  exact congrArg₂ (schubertLineBundle P w) (Subtype.ext hqwtC) (Subtype.ext (by simp [hwt, hqwt]))

omit [P.IsRootSystem] in
private lemma walkTerm_eq_of_invariants {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ Ξ : List ι} {w : P.weylGroup} (d₁ : DecoratedWalk P b Γ w) (d₂ : DecoratedWalk P b Ξ w)
    (hsign : walkSign P b Ξ d₂.1.1 d₂.1.2 = walkSign P b Γ d₁.1.1 d₁.1.2)
    (hend : walkEnd P d₂.1.1 = walkEnd P d₁.1.1)
    (hqwt : qwt P b Ξ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2)
    (hqwtC : qwtCoroot P b Ξ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2)
    (hwt : walkWt P b lam Ξ d₂.1.1 = walkWt P b lam Γ d₁.1.1)
    (hdeg : walkDeg P b lam Ξ d₂.1.1 d₂.1.2 = walkDeg P b lam Γ d₁.1.1 d₁.1.2) :
    walkTerm P b lam hlam Ξ w d₂ = walkTerm P b lam hlam Γ w d₁ := by
  rw [walkTerm_def, walkTerm_def, hsign, hdeg, hend]
  exact congrArg _ (congrArg₂ (schubertLineBundle P (walkEnd P d₁.1.1))
    (Subtype.ext hqwtC) (Subtype.ext (by dsimp only; rw [hwt, hqwt])))

omit [P.IsRootSystem] in
private lemma walkTerm_eq_neg_of_invariants {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ : List ι} {w : P.weylGroup} (d₁ d₂ : DecoratedWalk P b Γ w)
    (hsign : walkSign P b Γ d₂.1.1 d₂.1.2 = -walkSign P b Γ d₁.1.1 d₁.1.2)
    (hend : walkEnd P d₂.1.1 = walkEnd P d₁.1.1)
    (hqwt : qwt P b Γ d₂.1.1 d₂.1.2 = qwt P b Γ d₁.1.1 d₁.1.2)
    (hqwtC : qwtCoroot P b Γ d₂.1.1 d₂.1.2 = qwtCoroot P b Γ d₁.1.1 d₁.1.2)
    (hwt : walkWt P b lam Γ d₂.1.1 = walkWt P b lam Γ d₁.1.1)
    (hdeg : walkDeg P b lam Γ d₂.1.1 d₂.1.2 = walkDeg P b lam Γ d₁.1.1 d₁.1.2) :
    walkTerm P b lam hlam Γ w d₂ = -walkTerm P b lam hlam Γ w d₁ := by
  rw [walkTerm_def, walkTerm_def, hsign, map_neg, neg_mul, neg_smul, hdeg, hend]
  exact congrArg Neg.neg (congrArg _ (congrArg₂ (schubertLineBundle P (walkEnd P d₁.1.1))
    (Subtype.ext hqwtC) (Subtype.ext (by dsimp only; rw [hwt, hqwt]))))

/-- **Generic bijection-and-involution cancellation lemma**: an invariant-preserving bijection
between `S₁ ⊆ DecoratedWalk P b Γ w` and `S₂ ⊆ DecoratedWalk P b Ξ w`, together with
sign-reversing involutions on `S₁ᶜ` and `S₂ᶜ`, implies `walkSum Γ w = walkSum Ξ w`. -/
theorem walkSum_eq_of_bij_and_involutions {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ Ξ : List ι} {w : P.weylGroup}
    (S₁ : Set (DecoratedWalk P b Γ w)) (S₂ : Set (DecoratedWalk P b Ξ w)) (e : S₁ ≃ S₂)
    (he_sign : ∀ d : S₁, walkSign P b Ξ (e d).1.1.1 (e d).1.1.2 = walkSign P b Γ d.1.1.1 d.1.1.2)
    (he_end : ∀ d : S₁, walkEnd P (e d).1.1.1 = walkEnd P d.1.1.1)
    (he_qwt : ∀ d : S₁, qwt P b Ξ (e d).1.1.1 (e d).1.1.2 = qwt P b Γ d.1.1.1 d.1.1.2)
    (he_qwtC : ∀ d : S₁, qwtCoroot P b Ξ (e d).1.1.1 (e d).1.1.2 = qwtCoroot P b Γ d.1.1.1 d.1.1.2)
    (he_wt : ∀ d : S₁, walkWt P b lam Ξ (e d).1.1.1 = walkWt P b lam Γ d.1.1.1)
    (he_deg : ∀ d : S₁,
      walkDeg P b lam Ξ (e d).1.1.1 (e d).1.1.2 = walkDeg P b lam Γ d.1.1.1 d.1.1.2)
    (f₁ : (S₁ᶜ : Set (DecoratedWalk P b Γ w)) → (S₁ᶜ : Set (DecoratedWalk P b Γ w)))
    (hf₁ : Function.Involutive f₁)
    (hf₁_sign : ∀ d : (S₁ᶜ : Set _),
      walkSign P b Γ (f₁ d).1.1.1 (f₁ d).1.1.2 = -walkSign P b Γ d.1.1.1 d.1.1.2)
    (hf₁_end : ∀ d : (S₁ᶜ : Set _), walkEnd P (f₁ d).1.1.1 = walkEnd P d.1.1.1)
    (hf₁_qwt : ∀ d : (S₁ᶜ : Set _), qwt P b Γ (f₁ d).1.1.1 (f₁ d).1.1.2 = qwt P b Γ d.1.1.1 d.1.1.2)
    (hf₁_qwtC : ∀ d : (S₁ᶜ : Set _),
      qwtCoroot P b Γ (f₁ d).1.1.1 (f₁ d).1.1.2 = qwtCoroot P b Γ d.1.1.1 d.1.1.2)
    (hf₁_wt : ∀ d : (S₁ᶜ : Set _), walkWt P b lam Γ (f₁ d).1.1.1 = walkWt P b lam Γ d.1.1.1)
    (hf₁_deg : ∀ d : (S₁ᶜ : Set _),
      walkDeg P b lam Γ (f₁ d).1.1.1 (f₁ d).1.1.2 = walkDeg P b lam Γ d.1.1.1 d.1.1.2)
    (f₂ : (S₂ᶜ : Set (DecoratedWalk P b Ξ w)) → (S₂ᶜ : Set (DecoratedWalk P b Ξ w)))
    (hf₂ : Function.Involutive f₂)
    (hf₂_sign : ∀ d : (S₂ᶜ : Set _),
      walkSign P b Ξ (f₂ d).1.1.1 (f₂ d).1.1.2 = -walkSign P b Ξ d.1.1.1 d.1.1.2)
    (hf₂_end : ∀ d : (S₂ᶜ : Set _), walkEnd P (f₂ d).1.1.1 = walkEnd P d.1.1.1)
    (hf₂_qwt : ∀ d : (S₂ᶜ : Set _), qwt P b Ξ (f₂ d).1.1.1 (f₂ d).1.1.2 = qwt P b Ξ d.1.1.1 d.1.1.2)
    (hf₂_qwtC : ∀ d : (S₂ᶜ : Set _),
      qwtCoroot P b Ξ (f₂ d).1.1.1 (f₂ d).1.1.2 = qwtCoroot P b Ξ d.1.1.1 d.1.1.2)
    (hf₂_wt : ∀ d : (S₂ᶜ : Set _), walkWt P b lam Ξ (f₂ d).1.1.1 = walkWt P b lam Ξ d.1.1.1)
    (hf₂_deg : ∀ d : (S₂ᶜ : Set _),
      walkDeg P b lam Ξ (f₂ d).1.1.1 (f₂ d).1.1.2 = walkDeg P b lam Ξ d.1.1.1 d.1.1.2) :
    walkSum P b lam hlam Γ w = walkSum P b lam hlam Ξ w := by
  classical
  rw [walkSum_def, walkSum_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d ↦ d ∈ S₁),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d ↦ d ∈ S₂)]
  have h1 := sum_filter_mem_eq_sum_subtype P S₁ (walkTerm P b lam hlam Γ w)
  have h2 := sum_filter_mem_eq_sum_subtype P S₂ (walkTerm P b lam hlam Ξ w)
  have h1c := sum_filter_mem_eq_sum_subtype P S₁ᶜ (walkTerm P b lam hlam Γ w)
  have h2c := sum_filter_mem_eq_sum_subtype P S₂ᶜ (walkTerm P b lam hlam Ξ w)
  simp only [Set.mem_compl_iff] at h1c h2c
  rw [h1, h2, h1c, h2c]
  have hzero₁ : ∑ d : (S₁ᶜ : Set _), walkTerm P b lam hlam Γ w d.1 = 0 :=
    sum_eq_zero_of_sign_reversing_involution P _ f₁ hf₁ fun d ↦
      walkTerm_eq_neg_of_invariants P b hlam d.1 (f₁ d).1
        (hf₁_sign d) (hf₁_end d) (hf₁_qwt d) (hf₁_qwtC d) (hf₁_wt d) (hf₁_deg d)
  have hzero₂ : ∑ d : (S₂ᶜ : Set _), walkTerm P b lam hlam Ξ w d.1 = 0 :=
    sum_eq_zero_of_sign_reversing_involution P _ f₂ hf₂ fun d ↦
      walkTerm_eq_neg_of_invariants P b hlam d.1 (f₂ d).1
        (hf₂_sign d) (hf₂_end d) (hf₂_qwt d) (hf₂_qwtC d) (hf₂_wt d) (hf₂_deg d)
  rw [hzero₁, hzero₂, add_zero, add_zero]
  exact Fintype.sum_equiv e _ _ fun d ↦
    (walkTerm_eq_of_invariants P b hlam d.1 (e d).1
      (he_sign d) (he_end d) (he_qwt d) (he_qwtC d) (he_wt d) (he_deg d)).symm

/-- Specialization of `walkSum_eq_of_bij_and_involutions` with `S₂ = Set.univ`. -/
theorem walkSum_eq_of_bij_and_left_involution {lam : M} (hlam : lam ∈ P.weightLattice)
    {Γ Ξ : List ι} {w : P.weylGroup}
    (S₁ : Set (DecoratedWalk P b Γ w)) (e : S₁ ≃ DecoratedWalk P b Ξ w)
    (he_sign : ∀ d : S₁, walkSign P b Ξ (e d).1.1 (e d).1.2 = walkSign P b Γ d.1.1.1 d.1.1.2)
    (he_end : ∀ d : S₁, walkEnd P (e d).1.1 = walkEnd P d.1.1.1)
    (he_qwt : ∀ d : S₁, qwt P b Ξ (e d).1.1 (e d).1.2 = qwt P b Γ d.1.1.1 d.1.1.2)
    (he_qwtC : ∀ d : S₁, qwtCoroot P b Ξ (e d).1.1 (e d).1.2 = qwtCoroot P b Γ d.1.1.1 d.1.1.2)
    (he_wt : ∀ d : S₁, walkWt P b lam Ξ (e d).1.1 = walkWt P b lam Γ d.1.1.1)
    (he_deg : ∀ d : S₁, walkDeg P b lam Ξ (e d).1.1 (e d).1.2 = walkDeg P b lam Γ d.1.1.1 d.1.1.2)
    (f₁ : (S₁ᶜ : Set (DecoratedWalk P b Γ w)) → (S₁ᶜ : Set (DecoratedWalk P b Γ w)))
    (hf₁ : Function.Involutive f₁)
    (hf₁_sign : ∀ d : (S₁ᶜ : Set _),
      walkSign P b Γ (f₁ d).1.1.1 (f₁ d).1.1.2 = -walkSign P b Γ d.1.1.1 d.1.1.2)
    (hf₁_end : ∀ d : (S₁ᶜ : Set _), walkEnd P (f₁ d).1.1.1 = walkEnd P d.1.1.1)
    (hf₁_qwt : ∀ d : (S₁ᶜ : Set _), qwt P b Γ (f₁ d).1.1.1 (f₁ d).1.1.2 = qwt P b Γ d.1.1.1 d.1.1.2)
    (hf₁_qwtC : ∀ d : (S₁ᶜ : Set _),
      qwtCoroot P b Γ (f₁ d).1.1.1 (f₁ d).1.1.2 = qwtCoroot P b Γ d.1.1.1 d.1.1.2)
    (hf₁_wt : ∀ d : (S₁ᶜ : Set _), walkWt P b lam Γ (f₁ d).1.1.1 = walkWt P b lam Γ d.1.1.1)
    (hf₁_deg : ∀ d : (S₁ᶜ : Set _),
      walkDeg P b lam Γ (f₁ d).1.1.1 (f₁ d).1.1.2 = walkDeg P b lam Γ d.1.1.1 d.1.1.2) :
    walkSum P b lam hlam Γ w = walkSum P b lam hlam Ξ w :=
  walkSum_eq_of_bij_and_involutions P b hlam S₁ Set.univ (e.trans (Equiv.Set.univ _).symm)
    he_sign he_end he_qwt he_qwtC he_wt he_deg
    f₁ hf₁ hf₁_sign hf₁_end hf₁_qwt hf₁_qwtC hf₁_wt hf₁_deg
    (fun d ↦ False.elim (d.2 trivial)) (fun d ↦ False.elim (d.2 trivial))
    (fun d ↦ False.elim (d.2 trivial)) (fun d ↦ False.elim (d.2 trivial))
    (fun d ↦ False.elim (d.2 trivial)) (fun d ↦ False.elim (d.2 trivial))
    (fun d ↦ False.elim (d.2 trivial)) (fun d ↦ False.elim (d.2 trivial))

end WalkSum

/-! ### Non-vacuity and non-tautology witnesses on type `A₂` -/

section Witnesses

/-- Non-vacuity witness for `IsQuantumWalk`: on `A₂`, `1 → s₀` along `[α₀]` is a quantum walk. -/
theorem exists_isQuantumWalk_typeA_two :
    let ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
    let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 2).rationalBase ht
    ∃ (Γ : List (Fin (TauCeti.DynkinType.A 2).numRoots)) (w : P.weylGroup)
      (ws : Fin (Γ.length + 1) → P.weylGroup), IsQuantumWalk P b Γ w ws := by
  dsimp only
  have ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
  let b := (TauCeti.DynkinType.A 2).rationalBase ht
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  have hα₀ : α₀ ∈ b.support := (TauCeti.DynkinType.A 2).simpleIndex_mem_support ⟨0, by decide⟩
  let ws : Fin ([α₀].length + 1) → P.weylGroup := ![1, RootPairing.weylGroup.ofIdx P α₀]
  refine ⟨[α₀], 1, ws, rfl, fun t ↦ ?_⟩
  rw [Fin.eq_zero t]; right
  refine ⟨by
    change RootPairing.weylGroup.ofIdx P α₀ = RootPairing.weylGroup.ofIdx P α₀ * 1
    exact (mul_one _).symm, (TauCeti.qbgEdge_iff P b _ _).mpr (Or.inl ?_)⟩
  have hpos : b.IsPos α₀ := b.isPos_of_mem_support hα₀
  have h1 : TauCeti.posRootAbs P b (P.weylGroupToPerm (1 : P.weylGroup)⁻¹ α₀) = α₀ := by
    rw [inv_one, map_one, Equiv.Perm.coe_one, id_eq, TauCeti.posRootAbs_of_isPos P b hpos]
  change TauCeti.IsBruhatEdge P b 1 (TauCeti.posRootAbs P b (P.weylGroupToPerm 1⁻¹ α₀))
  rw [h1, TauCeti.isBruhatEdge_of_mem_support_iff P b 1 hα₀, map_one, Equiv.Perm.coe_one, id_eq]
  exact hpos

/-- Non-tautology witness for `IsQuantumWalk`: on `A₂`, starting at `s₀ ≠ 1` fails. -/
theorem exists_not_isQuantumWalk_typeA_two :
    let ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
    let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 2).rationalBase ht
    ∃ (Γ : List (Fin (TauCeti.DynkinType.A 2).numRoots)) (w : P.weylGroup)
      (ws : Fin (Γ.length + 1) → P.weylGroup), ¬ IsQuantumWalk P b Γ w ws := by
  dsimp only
  have ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  exact ⟨[], 1, fun _ ↦ RootPairing.weylGroup.ofIdx P α₀,
    fun h ↦ RootPairing.weylGroup.ofIdx_ne_one P α₀ h.1⟩

/-- Non-vacuity witness for `DecoratedWalk`: on `A₂`, there is a decorated walk along `[-α₀]` with
an active decoration `bb 0 = true`. -/
theorem exists_decoratedWalk_typeA_two :
    let ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
    let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 2).rationalBase ht
    ∃ (Γ : List (Fin (TauCeti.DynkinType.A 2).numRoots)) (w : P.weylGroup)
      (d : DecoratedWalk P b Γ w), ∃ t : Fin Γ.length, d.1.2 t = true := by
  dsimp only
  have ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
  let P := (TauCeti.DynkinType.A 2).rationalRootSystem ht
  let b := (TauCeti.DynkinType.A 2).rationalBase ht
  let α₀ := (TauCeti.DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  have hα₀ : α₀ ∈ b.support := (TauCeti.DynkinType.A 2).simpleIndex_mem_support ⟨0, by decide⟩
  refine ⟨[negRoot P α₀], 1,
    ⟨(fun _ ↦ 1, fun _ ↦ true), ⟨⟨rfl, fun _ ↦ Or.inl rfl⟩, fun t ht' ↦ ?_⟩⟩, ⟨0, by simp⟩, rfl⟩
  exfalso; apply ht'; rw [mem_staySimpleSet, Fin.eq_zero t]
  refine ⟨rfl, ?_⟩
  change negRoot P (P.weylGroupToPerm (1 : P.weylGroup)⁻¹ (negRoot P α₀)) ∈ b.support
  rw [inv_one, map_one, Equiv.Perm.coe_one, id_eq, negRoot_negRoot]; exact hα₀

end Witnesses

end RootPairing.SemiInfiniteFlag
