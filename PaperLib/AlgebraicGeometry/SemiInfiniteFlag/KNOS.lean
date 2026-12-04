module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.Basic

import Mathlib.Tactic.Ring

/-!
# KNOS Combinatorics for Minuscule Inverse $K$-Chevalley Formulas

Under standard Lean axioms, combinatorial infrastructure for the Kouno–Naito–Orr–Sagaki
(2021, §3) inverse $K$-Chevalley formula for minuscule weights in simply-laced types:

1. **KNOS positive-root sequence (`\vec{\eta}`)**: `minusculePrefixRoots`, `minusculeSuffixRoots`,
   and `knosRootSeq` attached to reduced words `ωx, ωy` spelling `x` and `y`.
2. **KNOS decorated walks and signs**: `knosStayNegSet`, `knosStayPosSet`, `knosStaySet`,
   `IsKNOSDecoratedWalk`, `KNOSDecoratedWalk`, `instFintypeKNOSDecoratedWalk`, and `knosSign`.
3. **KNOS weights, $q$-degrees, and walk sum**: `knosWtStep`, `knosWtPrefix`, `knosWt`,
   `knosDegMinus`, `knosDegPlus`, `knosDeg`, the closed-form quadratic identity
   `knosDeg_eq_half_intForm_add`, `knosWalkTerm`, and `knosWalkSum`.

## Main declarations

* `RootPairing.SemiInfiniteFlag.minusculePrefixRoots`, `minusculeSuffixRoots`, `knosRootSeq`
* `RootPairing.SemiInfiniteFlag.knosStayNegSet`, `knosStayPosSet`, `knosStaySet`,
  `IsKNOSDecoratedWalk`, `KNOSDecoratedWalk`, `knosSign`
* `RootPairing.SemiInfiniteFlag.knosWtStep`, `knosWtPrefix`, `knosWt`, `knosDegMinus`,
  `knosDegPlus`, `knosDeg`, `knosDeg_eq_half_intForm_add`, `knosWalkTerm`, `knosWalkSum`
-/

public section

namespace RootPairing.SemiInfiniteFlag

/-! ### 1. KNOS positive-root sequence `\vec{\eta}` -/

section RootSeq

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- The positive root prefix `[β_a, …, β_1]` attached to a reduced word `ωx` spelling `x`:
`β_{a - t} = s_{j_a} ⋯ s_{j_{a - t + 1}}(α_{j_{a - t}})`. -/
noncomputable def minusculePrefixRoots (ωx : List b.support) : List ι :=
  (List.finRange ωx.length).map fun t ↦
    P.weylGroupToPerm ((TauCeti.weylCoxeterSystem P b).wordProd (ωx.take t.1)) (ωx[t.1]'t.2).1

/-- Definitional unfolding of `minusculePrefixRoots`. -/
lemma minusculePrefixRoots_def (ωx : List b.support) :
    minusculePrefixRoots P b ωx = (List.finRange ωx.length).map fun t ↦
      P.weylGroupToPerm ((TauCeti.weylCoxeterSystem P b).wordProd (ωx.take t.1))
        (ωx[t.1]'t.2).1 := (rfl)

@[simp] theorem length_minusculePrefixRoots (ωx : List b.support) :
    (minusculePrefixRoots P b ωx).length = ωx.length := by
  simp [minusculePrefixRoots_def]

theorem getElem_minusculePrefixRoots (ωx : List b.support) {t : ℕ}
    (ht : t < (minusculePrefixRoots P b ωx).length) :
    (minusculePrefixRoots P b ωx)[t] =
      P.weylGroupToPerm ((TauCeti.weylCoxeterSystem P b).wordProd (ωx.take t))
        (ωx[t]'(by simpa using ht)).1 := by
  simp [minusculePrefixRoots_def]

/-- The positive root suffix `[ζ_1, …, ζ_b]` attached to a reduced word `ωy` spelling `y`. -/
noncomputable def minusculeSuffixRoots (ωy : List b.support) : List ι :=
  (List.finRange ωy.length).map (b.reducedWordRoot ωy)

/-- Definitional unfolding of `minusculeSuffixRoots`. -/
lemma minusculeSuffixRoots_def (ωy : List b.support) :
    minusculeSuffixRoots P b ωy = (List.finRange ωy.length).map (b.reducedWordRoot ωy) := (rfl)

@[simp] theorem length_minusculeSuffixRoots (ωy : List b.support) :
    (minusculeSuffixRoots P b ωy).length = ωy.length := by
  simp [minusculeSuffixRoots_def]

theorem getElem_minusculeSuffixRoots (ωy : List b.support) {d : ℕ}
    (hd : d < (minusculeSuffixRoots P b ωy).length) :
    (minusculeSuffixRoots P b ωy)[d] = b.reducedWordRoot ωy ⟨d, by simpa using hd⟩ := by
  simp [minusculeSuffixRoots_def]

/-- The KNOS positive-root sequence `\vec{\eta} = (β_a, …, β_1, ζ_1, …, ζ_b)`. -/
noncomputable def knosRootSeq (ωx ωy : List b.support) : List ι :=
  minusculePrefixRoots P b ωx ++ minusculeSuffixRoots P b ωy

/-- Definitional unfolding of `knosRootSeq`. -/
lemma knosRootSeq_def (ωx ωy : List b.support) :
    knosRootSeq P b ωx ωy = minusculePrefixRoots P b ωx ++ minusculeSuffixRoots P b ωy := (rfl)

@[simp] theorem length_knosRootSeq (ωx ωy : List b.support) :
    (knosRootSeq P b ωx ωy).length = ωx.length + ωy.length := by
  simp [knosRootSeq_def]

end RootSeq

/-! ### 2. KNOS decorated walks, signs, weights, and $q$-degrees -/

section KNOSCombinatorics

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

section Walks

variable (ωx ωy : List b.support) (ws : Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup)

/-- Steps `t < a` where `w_t = w_{t-1}` and `w_{t-1}⁻¹ η_t` is a simple root (`S⁻(w)^KNOS`). -/
noncomputable def knosStayNegSet : Finset (Fin (knosRootSeq P b ωx ωy).length) :=
  @Finset.filter _ (fun t : Fin (knosRootSeq P b ωx ωy).length ↦ t.1 < ωx.length ∧
    ws t.succ = ws t.castSucc ∧
    P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t] ∈ b.support)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `knosStayNegSet`. -/
lemma knosStayNegSet_def :
    knosStayNegSet P b ωx ωy ws =
      @Finset.filter _ (fun t : Fin (knosRootSeq P b ωx ωy).length ↦ t.1 < ωx.length ∧
        ws t.succ = ws t.castSucc ∧
        P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t] ∈ b.support)
        (Classical.decPred _) Finset.univ := (rfl)

@[simp] theorem mem_knosStayNegSet {ωx ωy : List b.support}
    {ws : Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup}
    {t : Fin (knosRootSeq P b ωx ωy).length} :
    t ∈ knosStayNegSet P b ωx ωy ws ↔ t.1 < ωx.length ∧ ws t.succ = ws t.castSucc ∧
      P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t] ∈ b.support := by
  simp only [knosStayNegSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Steps `a ≤ t` where `w_t = w_{t-1}` and `-w_{t-1}⁻¹ η_t` is a simple root (`S⁺(w)^KNOS`). -/
noncomputable def knosStayPosSet : Finset (Fin (knosRootSeq P b ωx ωy).length) :=
  @Finset.filter _ (fun t : Fin (knosRootSeq P b ωx ωy).length ↦ ωx.length ≤ t.1 ∧
    ws t.succ = ws t.castSucc ∧
    P.reflectionPerm (P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t])
      (P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t]) ∈ b.support)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `knosStayPosSet`. -/
lemma knosStayPosSet_def :
    knosStayPosSet P b ωx ωy ws =
      @Finset.filter _ (fun t : Fin (knosRootSeq P b ωx ωy).length ↦ ωx.length ≤ t.1 ∧
        ws t.succ = ws t.castSucc ∧
        P.reflectionPerm (P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t])
          (P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t]) ∈ b.support)
        (Classical.decPred _) Finset.univ := (rfl)

@[simp] theorem mem_knosStayPosSet {ωx ωy : List b.support}
    {ws : Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup}
    {t : Fin (knosRootSeq P b ωx ωy).length} :
    t ∈ knosStayPosSet P b ωx ωy ws ↔ ωx.length ≤ t.1 ∧ ws t.succ = ws t.castSucc ∧
      P.reflectionPerm (P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t])
        (P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t]) ∈ b.support := by
  simp only [knosStayPosSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Combined KNOS decoration support `S(w)^KNOS = S⁻(w)^KNOS ∪ S⁺(w)^KNOS`. -/
noncomputable def knosStaySet : Finset (Fin (knosRootSeq P b ωx ωy).length) :=
  knosStayNegSet P b ωx ωy ws ∪ knosStayPosSet P b ωx ωy ws

/-- Definitional unfolding of `knosStaySet`. -/
lemma knosStaySet_def :
    knosStaySet P b ωx ωy ws = knosStayNegSet P b ωx ωy ws ∪ knosStayPosSet P b ωx ωy ws := (rfl)

@[simp] theorem mem_knosStaySet {ωx ωy : List b.support}
    {ws : Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup}
    {t : Fin (knosRootSeq P b ωx ωy).length} :
    t ∈ knosStaySet P b ωx ωy ws ↔
      t ∈ knosStayNegSet P b ωx ωy ws ∨ t ∈ knosStayPosSet P b ωx ωy ws := by
  rw [knosStaySet_def, Finset.mem_union]

/-- Predicate characterizing KNOS decorated walks `(w, b) ∈ \tilde{QW}_{λ, w}^KNOS`. -/
@[expose] def IsKNOSDecoratedWalk (w : P.weylGroup)
    (ws : Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup)
    (bb : Fin (knosRootSeq P b ωx ωy).length → Bool) : Prop :=
  IsQuantumWalk P b (knosRootSeq P b ωx ωy) w ws ∧
    ∀ t, t ∉ knosStaySet P b ωx ωy ws → bb t = false

/-- Definitional unfolding of `IsKNOSDecoratedWalk`. -/
lemma isKNOSDecoratedWalk_def (w : P.weylGroup)
    (ws : Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup)
    (bb : Fin (knosRootSeq P b ωx ωy).length → Bool) :
    IsKNOSDecoratedWalk P b ωx ωy w ws bb =
      (IsQuantumWalk P b (knosRootSeq P b ωx ωy) w ws ∧
        ∀ t, t ∉ knosStaySet P b ωx ωy ws → bb t = false) := (rfl)

@[simp] theorem isKNOSDecoratedWalk_iff (w : P.weylGroup)
    (ws : Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup)
    (bb : Fin (knosRootSeq P b ωx ωy).length → Bool) :
    IsKNOSDecoratedWalk P b ωx ωy w ws bb ↔
      IsQuantumWalk P b (knosRootSeq P b ωx ωy) w ws ∧
        ∀ t, t ∉ knosStaySet P b ωx ωy ws → bb t = false := Iff.rfl

/-- The finite subtype of KNOS decorated walks along `knosRootSeq P b ωx ωy` starting at `w`. -/
abbrev KNOSDecoratedWalk (w : P.weylGroup) :=
  {p : (Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup) ×
      (Fin (knosRootSeq P b ωx ωy).length → Bool) // IsKNOSDecoratedWalk P b ωx ωy w p.1 p.2}

/-- The KNOS sign `(-1)^{(w, b)} ∈ {±1}`. -/
noncomputable def knosSign (bb : Fin (knosRootSeq P b ωx ωy).length → Bool) : ℤ :=
  (∏ _t ∈ @Finset.filter _ (fun t : Fin (knosRootSeq P b ωx ωy).length ↦
      t.1 < ωx.length ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.succ) <
        (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc))
      (Classical.decPred _) Finset.univ, (-1 : ℤ)) *
  (∏ _t ∈ @Finset.filter _ (fun t : Fin (knosRootSeq P b ωx ωy).length ↦
      ωx.length ≤ t.1 ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc) <
        (TauCeti.weylCoxeterSystem P b).length (ws t.succ))
      (Classical.decPred _) Finset.univ, (-1 : ℤ)) *
  (∏ t ∈ knosStaySet P b ωx ωy ws, if bb t then (-1 : ℤ) else 1)

/-- Definitional unfolding of `knosSign`. -/
lemma knosSign_def (bb : Fin (knosRootSeq P b ωx ωy).length → Bool) :
    knosSign P b ωx ωy ws bb =
      (∏ _t ∈ @Finset.filter _ (fun t : Fin (knosRootSeq P b ωx ωy).length ↦
          t.1 < ωx.length ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.succ) <
            (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc))
          (Classical.decPred _) Finset.univ, (-1 : ℤ)) *
      (∏ _t ∈ @Finset.filter _ (fun t : Fin (knosRootSeq P b ωx ωy).length ↦
          ωx.length ≤ t.1 ∧ (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc) <
            (TauCeti.weylCoxeterSystem P b).length (ws t.succ))
          (Classical.decPred _) Finset.univ, (-1 : ℤ)) *
      (∏ t ∈ knosStaySet P b ωx ωy ws, if bb t then (-1 : ℤ) else 1) := (rfl)

end Walks

variable [P.IsRootSystem]

/-- Finite enumeration of KNOS decorated walks along `knosRootSeq P b ωx ωy` starting at `w`. -/
noncomputable instance instFintypeKNOSDecoratedWalk (ωx ωy : List b.support) (w : P.weylGroup) :
    Fintype (KNOSDecoratedWalk P b ωx ωy w) :=
  let _ := RootPairing.finite_weylGroup P; Fintype.ofFinite _

section Stats

variable (ωx ωy : List b.support) (ws : Fin ((knosRootSeq P b ωx ωy).length + 1) → P.weylGroup)
  (bb : Fin (knosRootSeq P b ωx ωy).length → Bool)

/-- Single-step KNOS weight increment `d_t(w, b)`. -/
noncomputable def knosWtStep (t : Fin (knosRootSeq P b ωx ωy).length) : M :=
  let v := TauCeti.longestElement P b •
    P.root (P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t])
  @ite M (t ∈ knosStayNegSet P b ωx ωy ws) (Classical.propDecidable _) (if bb t then -v else 0)
    (@ite M (t ∈ knosStayPosSet P b ωx ωy ws) (Classical.propDecidable _) (if bb t then v else 0)
      (@ite M (t ∈ downStepSet P b (knosRootSeq P b ωx ωy) ws) (Classical.propDecidable _) v 0))

omit [P.IsRootSystem] in
/-- Definitional unfolding of `knosWtStep`. -/
lemma knosWtStep_def (t : Fin (knosRootSeq P b ωx ωy).length) :
    knosWtStep P b ωx ωy ws bb t =
      let v := TauCeti.longestElement P b •
        P.root (P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t])
      @ite M (t ∈ knosStayNegSet P b ωx ωy ws) (Classical.propDecidable _) (if bb t then -v else 0)
        (@ite M (t ∈ knosStayPosSet P b ωx ωy ws) (Classical.propDecidable _)
          (if bb t then v else 0)
          (@ite M (t ∈ downStepSet P b (knosRootSeq P b ωx ωy) ws)
            (Classical.propDecidable _) v 0)) := (rfl)

omit [P.IsRootSystem] in
theorem knosWtStep_mem_rootSpan (t : Fin (knosRootSeq P b ωx ωy).length) :
    knosWtStep P b ωx ωy ws bb t ∈ P.rootSpan ℤ := by
  have hv : TauCeti.longestElement P b •
      P.root (P.weylGroupToPerm (ws t.castSucc)⁻¹ (knosRootSeq P b ωx ωy)[t]) ∈ P.rootSpan ℤ :=
    weylGroup_smul_mem_rootSpan P _ (Submodule.subset_span ⟨_, rfl⟩)
  dsimp only [knosWtStep]
  split_ifs <;> first | exact neg_mem hv | exact hv | exact zero_mem _

/-- Partial KNOS weight `\wt_k(w, b)^KNOS` summed over steps `t < k`. -/
noncomputable def knosWtPrefix (k : ℕ) : M :=
  ∑ t ∈ (Finset.univ : Finset (Fin (knosRootSeq P b ωx ωy).length)).filter (fun t ↦ t.1 < k),
    knosWtStep P b ωx ωy ws bb t

omit [P.IsRootSystem] in
/-- Definitional unfolding of `knosWtPrefix`. -/
lemma knosWtPrefix_def (k : ℕ) :
    knosWtPrefix P b ωx ωy ws bb k =
      ∑ t ∈ (Finset.univ : Finset (Fin (knosRootSeq P b ωx ωy).length)).filter (fun t ↦ t.1 < k),
        knosWtStep P b ωx ωy ws bb t := (rfl)

omit [P.IsRootSystem] in
@[simp] theorem knosWtPrefix_zero : knosWtPrefix P b ωx ωy ws bb 0 = 0 := by
  simp [knosWtPrefix_def]

omit [P.IsRootSystem] in
theorem knosWtPrefix_succ {k : ℕ} (hk : k < (knosRootSeq P b ωx ωy).length) :
    knosWtPrefix P b ωx ωy ws bb (k + 1) =
      knosWtPrefix P b ωx ωy ws bb k + knosWtStep P b ωx ωy ws bb ⟨k, hk⟩ := by
  rw [knosWtPrefix_def, knosWtPrefix_def,
    show (Finset.univ : Finset (Fin (knosRootSeq P b ωx ωy).length)).filter (·.1 < k + 1) =
      insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin (knosRootSeq P b ωx ωy).length)).filter (·.1 < k))
      by ext t; simp [Fin.ext_iff]; omega,
    Finset.sum_insert (by simp), add_comm]

omit [P.IsRootSystem] in
theorem knosWtPrefix_mem_rootSpan (k : ℕ) : knosWtPrefix P b ωx ωy ws bb k ∈ P.rootSpan ℤ :=
  Submodule.sum_mem _ fun t _ ↦ knosWtStep_mem_rootSpan P b ωx ωy ws bb t

/-- Total KNOS weight `\wt(w, b)^KNOS := \wt_m(w, b)^KNOS`. -/
noncomputable def knosWt : M := knosWtPrefix P b ωx ωy ws bb (knosRootSeq P b ωx ωy).length

omit [P.IsRootSystem] in
/-- Definitional unfolding of `knosWt`. -/
lemma knosWt_def :
    knosWt P b ωx ωy ws bb = knosWtPrefix P b ωx ωy ws bb (knosRootSeq P b ωx ωy).length := (rfl)

omit [P.IsRootSystem] in
theorem knosWt_mem_rootSpan : knosWt P b ωx ωy ws bb ∈ P.rootSpan ℤ :=
  knosWtPrefix_mem_rootSpan P b ωx ωy ws bb _

/-- Negative-half KNOS degree recursion `\deg_t^-(w, b)^KNOS` (`0 ≤ t ≤ a`). -/
noncomputable def knosDegMinus : ℕ → ℤ
  | 0 => 0
  | k + 1 => if hk : k < (knosRootSeq P b ωx ωy).length then
      knosDegMinus k +
        intForm P b (knosWtStep P b ωx ωy ws bb ⟨k, hk⟩) (knosWtStep P b ωx ωy ws bb ⟨k, hk⟩) / 2 +
        intForm P b (knosWtStep P b ωx ωy ws bb ⟨k, hk⟩) (knosWtPrefix P b ωx ωy ws bb k)
    else knosDegMinus k

/-- Positive-half KNOS degree recursion `\deg_{a + d}^+(w, b)^KNOS` (`0 ≤ d ≤ b`). -/
noncomputable def knosDegPlus (lam : M) : ℕ → ℤ
  | 0 => knosDegMinus P b ωx ωy ws bb ωx.length +
      intForm P b (-(TauCeti.longestElement P b •
        (ws ⟨ωx.length, by simp⟩)⁻¹ • lam)) (knosWtPrefix P b ωx ωy ws bb ωx.length)
  | d + 1 => if hd : ωx.length + d < (knosRootSeq P b ωx ωy).length then
      knosDegPlus lam d + intForm P b (knosWtStep P b ωx ωy ws bb ⟨ωx.length + d, hd⟩)
        (knosWtStep P b ωx ωy ws bb ⟨ωx.length + d, hd⟩) / 2 +
        intForm P b (knosWtStep P b ωx ωy ws bb ⟨ωx.length + d, hd⟩)
          (knosWtPrefix P b ωx ωy ws bb (ωx.length + d))
    else knosDegPlus lam d

/-- Total KNOS $q$-degree `\deg(w, b)^KNOS := \deg_m^+(w, b)^KNOS`. -/
noncomputable def knosDeg (lam : M) : ℤ := knosDegPlus P b ωx ωy ws bb lam ωy.length

/-- Definitional unfolding of `knosDeg`. -/
lemma knosDeg_def (lam : M) :
    knosDeg P b ωx ωy ws bb lam = knosDegPlus P b ωx ωy ws bb lam ωy.length := (rfl)

/-- Closed form for `\deg(w, b)^KNOS` in simply-laced types: half the squared norm of
`\wt^KNOS` plus `(-w_∘ w_a⁻¹ λ, \wt_a^KNOS)`. -/
theorem knosDeg_eq_half_intForm_add (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (lam : M) :
    knosDeg P b ωx ωy ws bb lam =
      intForm P b (knosWt P b ωx ωy ws bb) (knosWt P b ωx ωy ws bb) / 2 +
        intForm P b (-(TauCeti.longestElement P b •
          (ws ⟨ωx.length, by simp⟩)⁻¹ • lam)) (knosWtPrefix P b ωx ωy ws bb ωx.length) := by
  have hstep : ∀ {u v : M}, u ∈ P.rootSpan ℤ → v ∈ P.rootSpan ℤ →
      intForm P b (u + v) (u + v) / 2 =
        intForm P b u u / 2 + intForm P b v v / 2 + intForm P b v u := fun {u v} hu hv ↦ by
    have huw := P.rootSpan_le_weightLattice hu; have hvw := P.rootSpan_le_weightLattice hv
    obtain ⟨ku, hku⟩ := even_intForm_self P b hcomm hu
    obtain ⟨kv, hkv⟩ := even_intForm_self P b hcomm hv
    rw [intForm_add_left P b huw hvw (add_mem hu hv), intForm_add_right P b huw hu hv,
      intForm_add_right P b hvw hu hv, intForm_comm P b hcomm hu hv, hku, hkv]; omega
  have hminus : ∀ k ≤ (knosRootSeq P b ωx ωy).length, knosDegMinus P b ωx ωy ws bb k =
      intForm P b (knosWtPrefix P b ωx ωy ws bb k) (knosWtPrefix P b ωx ωy ws bb k) / 2 := by
    intro k hk; induction k with
    | zero => simp [knosDegMinus]
    | succ k ih =>
      have hk' := Nat.lt_of_succ_le hk
      simp only [knosDegMinus, hk', ↓reduceDIte, ih (Nat.le_of_lt hk'),
        knosWtPrefix_succ P b ωx ωy ws bb hk']
      exact (hstep (knosWtPrefix_mem_rootSpan P b ωx ωy ws bb k)
        (knosWtStep_mem_rootSpan P b ωx ωy ws bb ⟨k, hk'⟩)).symm
  have hplus : ∀ d ≤ ωy.length, knosDegPlus P b ωx ωy ws bb lam d =
      intForm P b (knosWtPrefix P b ωx ωy ws bb (ωx.length + d))
        (knosWtPrefix P b ωx ωy ws bb (ωx.length + d)) / 2 +
      intForm P b (-(TauCeti.longestElement P b •
        (ws ⟨ωx.length, by simp⟩)⁻¹ • lam)) (knosWtPrefix P b ωx ωy ws bb ωx.length) := by
    intro d hd; induction d with
    | zero => simp only [knosDegPlus, add_zero, hminus ωx.length (by simp)]
    | succ d ih =>
      have hd' : ωx.length + d < (knosRootSeq P b ωx ωy).length := by simp; omega
      simp only [knosDegPlus, hd', ↓reduceDIte, ih (Nat.le_of_succ_le hd)]
      rw [← add_assoc, knosWtPrefix_succ P b ωx ωy ws bb hd',
        hstep (knosWtPrefix_mem_rootSpan P b ωx ωy ws bb (ωx.length + d))
          (knosWtStep_mem_rootSpan P b ωx ωy ws bb ⟨ωx.length + d, hd'⟩)]; ring
  rw [knosDeg_def, hplus ωy.length le_rfl, knosWt_def]; simp only [length_knosRootSeq]

end Stats

/-- Individual summand in the KNOS inverse $K$-Chevalley formula (Kouno–Naito–Orr–Sagaki 2021,
Thm. 3.14). -/
noncomputable def knosWalkTerm (lam : M) (hlam : lam ∈ P.weightLattice)
    (ωx ωy : List b.support) (w : P.weylGroup) (d : KNOSDecoratedWalk P b ωx ωy w) :
    SemiInfKGroup P :=
  (LaurentPolynomial.C (knosSign P b ωx ωy d.1.1 d.1.2) *
    LaurentPolynomial.T (knosDeg P b ωx ωy d.1.1 d.1.2 lam)) •
  schubertLineBundle P (walkEnd P d.1.1)
    ⟨rootToCorootEquiv P b (-(TauCeti.longestElement P b • knosWt P b ωx ωy d.1.1 d.1.2)),
      rootToCorootEquiv_mem_corootSpan P b
        (neg_mem (weylGroup_smul_mem_rootSpan P _ (knosWt_mem_rootSpan P b ωx ωy d.1.1 d.1.2)))⟩
    ⟨-(TauCeti.longestElement P b • (d.1.1 ⟨ωx.length, by simp⟩)⁻¹ • lam) +
        knosWt P b ωx ωy d.1.1 d.1.2,
      add_mem (neg_mem (P.weylGroup_smul_mem_weightLattice _
        (P.weylGroup_smul_mem_weightLattice _ hlam)))
        (P.rootSpan_le_weightLattice (knosWt_mem_rootSpan P b ωx ωy d.1.1 d.1.2))⟩

/-- Definitional unfolding of `knosWalkTerm`. -/
lemma knosWalkTerm_def (lam : M) (hlam : lam ∈ P.weightLattice)
    (ωx ωy : List b.support) (w : P.weylGroup) (d : KNOSDecoratedWalk P b ωx ωy w) :
    knosWalkTerm P b lam hlam ωx ωy w d =
      (LaurentPolynomial.C (knosSign P b ωx ωy d.1.1 d.1.2) *
        LaurentPolynomial.T (knosDeg P b ωx ωy d.1.1 d.1.2 lam)) •
      schubertLineBundle P (walkEnd P d.1.1)
        ⟨rootToCorootEquiv P b (-(TauCeti.longestElement P b • knosWt P b ωx ωy d.1.1 d.1.2)),
          rootToCorootEquiv_mem_corootSpan P b
            (neg_mem (weylGroup_smul_mem_rootSpan P _ (knosWt_mem_rootSpan P b ωx ωy d.1.1 d.1.2)))⟩
        ⟨-(TauCeti.longestElement P b • (d.1.1 ⟨ωx.length, by simp⟩)⁻¹ • lam) +
            knosWt P b ωx ωy d.1.1 d.1.2,
          add_mem (neg_mem (P.weylGroup_smul_mem_weightLattice _
            (P.weylGroup_smul_mem_weightLattice _ hlam)))
            (P.rootSpan_le_weightLattice (knosWt_mem_rootSpan P b ωx ωy d.1.1 d.1.2))⟩ := (rfl)

/-- The KNOS inverse $K$-Chevalley sum in `SemiInfKGroup P` (Kouno–Naito–Orr–Sagaki 2021,
Thm. 3.14). -/
noncomputable def knosWalkSum (lam : M) (hlam : lam ∈ P.weightLattice)
    (ωx ωy : List b.support) (w : P.weylGroup) : SemiInfKGroup P :=
  ∑ d : KNOSDecoratedWalk P b ωx ωy w, knosWalkTerm P b lam hlam ωx ωy w d

/-- Definitional unfolding of `knosWalkSum`. -/
lemma knosWalkSum_def (lam : M) (hlam : lam ∈ P.weightLattice)
    (ωx ωy : List b.support) (w : P.weylGroup) :
    knosWalkSum P b lam hlam ωx ωy w =
      ∑ d : KNOSDecoratedWalk P b ωx ωy w, knosWalkTerm P b lam hlam ωx ωy w d := (rfl)

end KNOSCombinatorics

end RootPairing.SemiInfiniteFlag
