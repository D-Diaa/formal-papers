module

public import PaperLib.SetTheory.FineStructureDeterminacy.RelConstructibleOrder
public import PaperLib.SetTheory.InnerModel.MostowskiCollapse

/-!
# Elementary Submodels of $L[a]$, Proper-Class Mostowski Collapse, and $V_\omega$ Enumeration

Building on the canonical $\mathcal{L}_{\in}$-definable global well-ordering of $L[a]$
(`PaperLib.SetTheory.FineStructureDeterminacy.RelConstructibleOrder`), this module establishes:

1. **Elementary submodels and Skolem minimality (`ZFClass.IsElemSubmodel`)**:
   the Tarski–Vaught criterion, automatic inclusion of $\emptyset$, $\omega$, and $V_\omega$ in
   every elementary submodel of an inner model, closure under `relConstructibleLT`-least witnesses,
   and closure of elementary submodels of $L[a]$ under arbitrary intersections.
2. **Proper-class Mostowski collapse onto $L[a]$ (`mostowskiImage_eq_relConstructibleClass`)**:
   pointwise fixation of $V_\omega$ and every $S \in X$ with $S \subseteq V_\omega$, and the
   identity `mostowskiImage (Subrel (· ∈ ·) (· ∈ X)) = relConstructibleClass (a : ZFClass)` for
   every unbounded elementary submodel $X \prec L[a]$ containing $a \subseteq V_\omega$.
3. **Canonical inner-model enumeration of $V_\omega$ (`ZFSet.eVOmega`, `ZFSet.enumVOmega`)**:
   proof that `relStageOrder ∅ ω` well-orders `vonNeumann ω` in order type $\omega$, giving a
   bijection `eVOmega : ℕ ≃ {z // z ∈ vonNeumann ω}` whose graph `enumVOmega` belongs to every
   inner model.

## Main declarations
* `ZFClass.IsElemSubmodel`, `ZFClass.isElemSubmodel_of_tarskiVaught`,
  `ZFClass.vonNeumann_omega0_subset_of_isElemSubmodel`,
  `ZFClass.least_witness_mem_of_isElemSubmodel`, `ZFClass.isElemSubmodel_iInter_relConstructible`.
* `ZFClass.mostowskiCollapse_eq_self_of_mem_vonNeumann_omega0`,
  `ZFClass.mostowskiCollapse_eq_self_of_subset_vonNeumann_omega0`,
  `ZFClass.mostowskiImage_eq_relConstructibleClass`.
* `ZFSet.vOmegaLT`, `ZFSet.isWellOrder_vOmegaLT`, `ZFSet.type_vOmegaLT_eq_omega0`, `ZFSet.eVOmega`,
  `ZFSet.enumVOmega`, `ZFSet.enumVOmega_mem_of_isInnerModel`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Order Ordinal

/-! ### Section 1: Elementary submodels of $L[a]$, Skolem minimality, and Mostowski collapse -/

namespace ZFClass

open ZFSet

/-- `X ≺ M` as an $\mathcal{L}_{\in}$-elementary submodel of a class `M : ZFClass`. -/
def IsElemSubmodel (X M : ZFClass.{u}) : Prop :=
  ∃ hsub : X ⊆ M,
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (xs : Fin n → X),
      φ.Realize Empty.elim xs ↔
        φ.Realize Empty.elim (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : M))

lemma IsElemSubmodel.subset {X M : ZFClass.{u}} (hX : IsElemSubmodel X M) : X ⊆ M := hX.1

lemma IsElemSubmodel.realize_iff {X M : ZFClass.{u}} (hX : IsElemSubmodel X M)
    {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (xs : Fin n → X) :
    φ.Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i ↦ (⟨(xs i).1, hX.subset (xs i).2⟩ : M)) :=
  hX.2 φ xs

@[simp]
lemma isElemSubmodel_refl (M : ZFClass.{u}) : IsElemSubmodel M M :=
  ⟨Set.Subset.rfl, fun _ _ ↦ Iff.rfl⟩

/-- **Tarski–Vaught test** for `IsElemSubmodel X M`. -/
theorem isElemSubmodel_of_tarskiVaught {X M : ZFClass.{u}} (hsub : X ⊆ M)
    (htv : ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty (n + 1)) (xs : Fin n → X),
      (∃ y : M, φ.Realize Empty.elim (Fin.snoc (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : M)) y)) →
      ∃ y : X, φ.Realize Empty.elim
        (Fin.snoc (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : M)) (⟨y.1, hsub y.2⟩ : M))) :
    IsElemSubmodel X M := by
  refine ⟨hsub, ?_⟩
  intro n φ
  induction φ with
  | falsum => intro _; rfl
  | equal t1 t2 =>
    intro xs
    have hval : ∀ t : Language.set.Term (Empty ⊕ Fin _),
        (t.realize (Sum.elim Empty.elim (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : M)))).1 =
          (t.realize (Sum.elim Empty.elim xs)).1 := by
      intro t; cases t with
      | var i => cases i with | inl e => exact e.elim | inr j => rfl
      | func f _ => exact Empty.elim f
    simp only [BoundedFormula.Realize, Subtype.ext_iff, hval]
  | rel R ts =>
    intro xs
    have hval : ∀ t : Language.set.Term (Empty ⊕ Fin _),
        (t.realize (Sum.elim Empty.elim (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : M)))).1 =
          (t.realize (Sum.elim Empty.elim xs)).1 := by
      intro t; cases t with
      | var i => cases i with | inl e => exact e.elim | inr j => rfl
      | func f _ => exact Empty.elim f
    cases R
    change ((ts 0).realize (Sum.elim Empty.elim xs)).1 ∈
        ((ts 1).realize (Sum.elim Empty.elim xs)).1 ↔
      ((ts 0).realize (Sum.elim Empty.elim (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : M)))).1 ∈
        ((ts 1).realize (Sum.elim Empty.elim (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : M)))).1
    simp only [hval]
  | imp φ1 φ2 ih1 ih2 =>
    intro xs
    simp only [BoundedFormula.realize_imp, ih1 xs, ih2 xs]
  | all ψ ih =>
    intro xs
    simp only [BoundedFormula.realize_all]
    have hsnoc : ∀ y : X,
        (fun i ↦
          let v : Fin _ → X := Fin.snoc xs y
          (⟨(v i).1, hsub (v i).2⟩ : M)) =
          Fin.snoc (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : M)) (⟨y.1, hsub y.2⟩ : M) := by
      intro y; ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc]
    constructor
    · intro hX yM
      by_contra hnot
      obtain ⟨yX, hyX⟩ := htv ψ.not xs ⟨yM, by simpa [BoundedFormula.realize_not] using hnot⟩
      have hX' := (ih (Fin.snoc xs yX)).mp (hX yX)
      rw [hsnoc] at hX'
      exact (by simpa [BoundedFormula.realize_not] using hyX : ¬ _) hX'
    · intro hM yX
      refine (ih (Fin.snoc xs yX)).mpr ?_
      rw [hsnoc]
      exact hM ⟨yX.1, hsub yX.2⟩

/-- Every elementary submodel of an inner model contains `∅`. -/
lemma empty_mem_of_isElemSubmodel {X M : ZFClass.{u}} (hM : M.IsInnerModel)
    (hX : IsElemSubmodel X M) : (∅ : ZFSet.{u}) ∈ X := by
  let φ : Language.set.BoundedFormula Empty 0 := (isEmptyF (lastVar 0)).ex
  have hM0 : φ.Realize (M := M) Empty.elim Fin.elim0 := by
    simp only [φ, realize_ex]
    refine ⟨⟨∅, hM.isRudimentaryClosed.empty_mem⟩, ?_⟩
    have habs := (isDelta0_isEmptyF (lastVar (α := Empty) 0)).realize_subtype_iff
      hM.isTransitiveClass Empty.elim
      (Fin.snoc Fin.elim0 (⟨∅, hM.isRudimentaryClosed.empty_mem⟩ : M))
    rw [← habs, realize_isEmptyF_zfSet]; rfl
  have hX0 := (hX.realize_iff φ Fin.elim0).mpr (by convert hM0 using 1)
  simp only [φ, realize_ex] at hX0
  obtain ⟨z, hz⟩ := hX0
  let vz : Fin 1 → X := Fin.snoc Fin.elim0 z
  have hzM := (hX.realize_iff (isEmptyF (lastVar 0)) vz).mp hz
  have habs := (isDelta0_isEmptyF (lastVar (α := Empty) 0)).realize_subtype_iff
    hM.isTransitiveClass Empty.elim (fun i ↦ (⟨(vz i).1, hX.subset (vz i).2⟩ : M))
  rw [← habs, realize_isEmptyF_zfSet] at hzM
  have hzEq : z.1 = ∅ := hzM
  exact hzEq ▸ z.2

/-- Every elementary submodel of an inner model contains `ZFSet.omega`. -/
lemma omega_mem_of_isElemSubmodel {X M : ZFClass.{u}} (hM : M.IsInnerModel)
    (hX : IsElemSubmodel X M) : (ZFSet.omega : ZFSet.{u}) ∈ X := by
  let φ : Language.set.BoundedFormula Empty 0 := (isOmegaF (lastVar 0)).ex
  have hM0 : φ.Realize (M := M) Empty.elim Fin.elim0 := by
    simp only [φ, realize_ex]
    refine ⟨⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩, ?_⟩
    have habs := (isDelta0_isOmegaF (lastVar (α := Empty) 0)).realize_subtype_iff
      hM.isTransitiveClass Empty.elim
      (Fin.snoc Fin.elim0 (⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩ : M))
    rw [← habs, realize_isOmegaF_zfSet]; rfl
  have hX0 := (hX.realize_iff φ Fin.elim0).mpr (by convert hM0 using 1)
  simp only [φ, realize_ex] at hX0
  obtain ⟨z, hz⟩ := hX0
  let vz : Fin 1 → X := Fin.snoc Fin.elim0 z
  have hzM := (hX.realize_iff (isOmegaF (lastVar 0)) vz).mp hz
  have habs := (isDelta0_isOmegaF (lastVar (α := Empty) 0)).realize_subtype_iff
    hM.isTransitiveClass Empty.elim (fun i ↦ (⟨(vz i).1, hX.subset (vz i).2⟩ : M))
  rw [← habs, realize_isOmegaF_zfSet] at hzM
  have hzEq : z.1 = ZFSet.omega := hzM
  exact hzEq ▸ z.2

/-- Every elementary submodel of an inner model is closed under `insert`. -/
lemma insert_mem_of_isElemSubmodel {X M : ZFClass.{u}} (hM : M.IsInnerModel)
    (hX : IsElemSubmodel X M) {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) :
    insert x y ∈ X := by
  let insF : Language.set.BoundedFormula Empty 3 :=
    isInsertF (liftT2 (lastVar 0)) (liftT (lastVar 1)) (lastVar 2)
  have hΔ0 : insF.IsDelta0 := isDelta0_isInsertF _ _ _
  let xM : M := ⟨x, hX.subset hx⟩
  let yM : M := ⟨y, hX.subset hy⟩
  have hM0 : insF.ex.Realize Empty.elim ![xM, yM] := by
    simp only [realize_ex]
    refine ⟨⟨insert x y, hM.isRudimentaryClosed.insert_mem (hX.subset hx) (hX.subset hy)⟩, ?_⟩
    have habs := hΔ0.realize_subtype_iff hM.isTransitiveClass Empty.elim
      (Fin.snoc ![xM, yM]
        (⟨insert x y, hM.isRudimentaryClosed.insert_mem (hX.subset hx) (hX.subset hy)⟩ : M))
    rw [← habs, realize_isInsertF_zfSet]
    rfl
  let xyX : Fin 2 → X := ![⟨x, hx⟩, ⟨y, hy⟩]
  have hX0 := (hX.realize_iff insF.ex xyX).mpr (by
    convert hM0 using 1; ext i; fin_cases i <;> rfl)
  simp only [realize_ex] at hX0
  obtain ⟨z, hz⟩ := hX0
  let vz : Fin 3 → X := Fin.snoc xyX z
  have hzM := (hX.realize_iff insF vz).mp hz
  have habs := hΔ0.realize_subtype_iff hM.isTransitiveClass Empty.elim
    (fun i ↦ (⟨(vz i).1, hX.subset (vz i).2⟩ : M))
  rw [← habs, realize_isInsertF_zfSet] at hzM
  have hzEq : z.1 = insert x y := hzM
  exact hzEq ▸ z.2

/-- Every elementary submodel of an inner model contains all of $V_\omega$. -/
lemma vonNeumann_omega0_subset_of_isElemSubmodel {X M : ZFClass.{u}} (hM : M.IsInnerModel)
    (hX : IsElemSubmodel X M) :
    (vonNeumann (Ordinal.omega0 : Ordinal.{u}) : ZFClass.{u}) ⊆ X := by
  have hfin : ∀ n : ℕ, (vonNeumann (n : Ordinal.{u}) : Set ZFSet.{u}).Finite := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, vonNeumann_add_one]
      refine Set.Finite.of_finite_image (f := fun y : ZFSet.{u} ↦ (y : Set ZFSet.{u}))
        (ih.powerset.subset ?_) (fun a _ b _ hab ↦ ZFSet.ext fun z ↦ Set.ext_iff.mp hab z)
      rintro _ ⟨y, hy, rfl⟩ z hz
      exact ZFSet.mem_powerset.mp hy hz
  have hnat : ∀ n : ℕ, ∀ z ∈ vonNeumann (n : Ordinal.{u}), z ∈ X := by
    intro n
    induction n with
    | zero => intro z hz; exact (notMem_empty z (by simp at hz)).elim
    | succ n ih =>
      intro z hz
      rw [Nat.cast_succ, vonNeumann_add_one, ZFSet.mem_powerset] at hz
      have hzfin : (z : Set ZFSet.{u}).Finite := (hfin n).subset fun y hy ↦ hz hy
      have hgen : ∀ S : Set ZFSet.{u}, S.Finite → (∀ y ∈ S, y ∈ X) →
          ∀ w : ZFSet.{u}, (∀ y, y ∈ w ↔ y ∈ S) → w ∈ X := by
        intro S hSf
        refine Set.Finite.induction_on S hSf ?_ ?_
        · intro _ w hw
          have hw0 : w = ∅ := ZFSet.ext fun y ↦ by simpa using hw y
          exact hw0 ▸ empty_mem_of_isElemSubmodel hM hX
        · intro u T huT _ ihT hsub w hw
          have hTsub : ∀ y ∈ T, y ∈ X := fun y hy ↦ hsub y (Set.mem_insert_of_mem u hy)
          have hw' : w = insert u (w \ {u}) := by
            ext y
            simp only [mem_insert_iff, mem_sdiff, mem_singleton, hw, Set.mem_insert_iff]
            by_cases hyu : y = u <;> simp [hyu]
          have hsdiff : ∀ y, y ∈ w \ {u} ↔ y ∈ T := by
            intro y
            simp only [mem_sdiff, mem_singleton, hw, Set.mem_insert_iff]
            exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne,
              fun hyT ↦ ⟨Or.inr hyT, fun hEq ↦ huT (hEq ▸ hyT)⟩⟩
          rw [hw']
          exact insert_mem_of_isElemSubmodel hM hX (hsub u (Set.mem_insert u T))
            (ihT hTsub (w \ {u}) hsdiff)
      exact hgen (z : Set ZFSet.{u}) hzfin (fun y hy ↦ ih y (hz hy)) z (fun _ ↦ Iff.rfl)
  intro z hz
  have hz' : z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) := hz
  rw [vonNeumann_of_isSuccPrelimit Ordinal.isSuccLimit_omega0.isSuccPrelimit,
    ZFSet.mem_iUnion] at hz'
  obtain ⟨⟨α, hα⟩, hzα⟩ := hz'
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
  exact hnat n z hzα

/-- **Skolem minimality**: every elementary submodel `X ≺ L[a]` containing `a` contains the
`relConstructibleLT a`-least witness in `L[a]` to every formula with parameters in `X`. -/
theorem least_witness_mem_of_isElemSubmodel {a : ZFSet.{u}}
    (haL : a ∈ relConstructibleClass (a : ZFClass.{u}))
    {X : ZFClass.{u}} (hX : IsElemSubmodel X (relConstructibleClass (a : ZFClass.{u})))
    (haX : a ∈ X) {n : ℕ} (φ : Language.set.BoundedFormula Empty (n + 1)) (xs : Fin n → X)
    {y0 : relConstructibleClass (a : ZFClass.{u})}
    (hy0 : φ.Realize Empty.elim (Fin.snoc (fun i ↦ ⟨(xs i).1, hX.subset (xs i).2⟩) y0))
    (hmin : ∀ z : relConstructibleClass (a : ZFClass.{u}),
      φ.Realize Empty.elim (Fin.snoc (fun i ↦ ⟨(xs i).1, hX.subset (xs i).2⟩) z) →
      ¬ relConstructibleLT a z.1 y0.1) :
    y0.1 ∈ X := by
  let L := relConstructibleClass (a : ZFClass.{u})
  have hL : L.IsInnerModel := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  have hwX : ZFSet.omega ∈ X := omega_mem_of_isElemSubmodel hL hX
  let liftTwo {m : ℕ} (ψ : Language.set.BoundedFormula Empty (m + 1)) :
      Language.set.BoundedFormula Empty (m + 3) :=
    ψ.liftAt 2 m
  have hliftTwo : ∀ {m : ℕ} (ψ : Language.set.BoundedFormula Empty (m + 1))
      (us : Fin m → L) (u1 u2 y : L),
      (liftTwo ψ).Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc us u1) u2) y) ↔
        ψ.Realize Empty.elim (Fin.snoc us y) := by
    intro m ψ us u1 u2 y
    have h := BoundedFormula.realize_liftAt (L := Language.set) (M := L) (n := m + 1)
      (n' := 2) (m := m) (Nat.le_succ m) (φ := ψ) (v := Empty.elim)
      (xs := Fin.snoc (Fin.snoc (Fin.snoc us u1) u2) y)
    rw [h]
    refine iff_of_eq (congrArg (BoundedFormula.Realize ψ Empty.elim) ?_)
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hge : ¬ (Fin.last m).1 < m := Nat.lt_irrefl m
      have hidx : (Fin.last m).addNat 2 = Fin.last (m + 2) := Fin.ext (by simp)
      simp only [Function.comp_apply, hge, ↓reduceIte, hidx, Fin.snoc_last]
    · have hlt : j.castSucc.1 < m := j.2
      have hidx : Fin.castAdd 2 j.castSucc = j.castSucc.castSucc.castSucc := Fin.ext rfl
      simp only [Function.comp_apply, hlt, ↓reduceIte, hidx, Fin.snoc_castSucc]
  let liftThree {m : ℕ} (ψ : Language.set.BoundedFormula Empty (m + 1)) :
      Language.set.BoundedFormula Empty (m + 4) :=
    ψ.liftAt 3 m
  have hliftThree : ∀ {m : ℕ} (ψ : Language.set.BoundedFormula Empty (m + 1))
      (us : Fin m → L) (u1 u2 y z : L),
      (liftThree ψ).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc us u1) u2) y) z) ↔
        ψ.Realize Empty.elim (Fin.snoc us z) := by
    intro m ψ us u1 u2 y z
    have h := BoundedFormula.realize_liftAt (L := Language.set) (M := L) (n := m + 1)
      (n' := 3) (m := m) (Nat.le_succ m) (φ := ψ) (v := Empty.elim)
      (xs := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc us u1) u2) y) z)
    rw [h]
    refine iff_of_eq (congrArg (BoundedFormula.Realize ψ Empty.elim) ?_)
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hge : ¬ (Fin.last m).1 < m := Nat.lt_irrefl m
      have hidx : (Fin.last m).addNat 3 = Fin.last (m + 3) := Fin.ext (by simp)
      simp only [Function.comp_apply, hge, ↓reduceIte, hidx, Fin.snoc_last]
    · have hlt : j.castSucc.1 < m := j.2
      have hidx : Fin.castAdd 3 j.castSucc = j.castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
      simp only [Function.comp_apply, hlt, ↓reduceIte, hidx, Fin.snoc_castSucc]
  let minBody : Language.set.BoundedFormula Empty (n + 3) :=
    liftTwo φ ⊓
    ((relConstructibleLTF (liftT3 (lastVar n)) (liftT2 (lastVar (n + 1)))
        (lastVar (n + 3)) (liftT (lastVar (n + 2)))).imp (liftThree φ).not).all
  let xsL : Fin n → L := fun i ↦ ⟨(xs i).1, hX.subset (xs i).2⟩
  let aL : L := ⟨a, haL⟩
  let wL : L := ⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩
  have hminReal : ∀ y : L,
      minBody.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc xsL aL) wL) y) ↔
        φ.Realize Empty.elim (Fin.snoc xsL y) ∧
        ∀ z : L, relConstructibleLT a z.1 y.1 → ¬ φ.Realize Empty.elim (Fin.snoc xsL z) := by
    intro y
    simp only [minBody, realize_inf, realize_all, realize_imp, realize_not, hliftTwo, hliftThree]
    refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
    rw [realize_relConstructibleLTF_iff hL _ _ _ _ Empty.elim _ (by simp [realize_liftT, wL])]
    simp only [realize_liftT, realize_lastVar, aL]
  have hML : minBody.ex.Realize Empty.elim (Fin.snoc (Fin.snoc xsL aL) wL) := by
    simp only [realize_ex]
    exact ⟨y0, (hminReal y0).mpr ⟨hy0, fun z hlt hφz ↦ hmin z hφz hlt⟩⟩
  let argsX : Fin (n + 2) → X :=
    Fin.snoc (Fin.snoc xs ⟨a, haX⟩) ⟨ZFSet.omega, hwX⟩
  have hargsEq : (fun i ↦ (⟨(argsX i).1, hX.subset (argsX i).2⟩ : L)) =
      Fin.snoc (Fin.snoc xsL aL) wL := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [argsX, wL]
    · refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [argsX, xsL, aL]
  have hXex := (hX.realize_iff minBody.ex argsX).mpr (hargsEq.symm ▸ hML)
  simp only [realize_ex] at hXex
  obtain ⟨y1, hy1⟩ := hXex
  let v1 : Fin (n + 3) → X := Fin.snoc argsX y1
  have hy1L := (hX.realize_iff minBody v1).mp hy1
  have hsnocEq : (fun i ↦ (⟨(v1 i).1, hX.subset (v1 i).2⟩ : L)) =
      Fin.snoc (Fin.snoc (Fin.snoc xsL aL) wL) ⟨y1.1, hX.subset y1.2⟩ := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [v1, Fin.snoc]
    · simp only [v1, Fin.snoc_castSucc]; exact congrFun hargsEq j
  rw [hsnocEq, hminReal] at hy1L
  rcases relConstructibleLT_trichotomous y0.2 (hX.subset y1.2) with hEq | h01 | h10
  · exact hEq ▸ y1.2
  · exact (hy1L.2 y0 h01 hy0).elim
  · exact (hmin ⟨y1.1, hX.subset y1.2⟩ hy1L.1 h10).elim

/-- Any intersection of elementary submodels of $L[a]$ containing `a` is an elementary submodel
of $L[a]$. -/
theorem isElemSubmodel_iInter_relConstructible {a : ZFSet.{u}}
    (haL : a ∈ relConstructibleClass (a : ZFClass.{u}))
    {ι : Type*} (X : ι → ZFClass.{u})
    (hX : ∀ i, IsElemSubmodel (X i) (relConstructibleClass (a : ZFClass.{u})))
    (haX : ∀ i, a ∈ X i) :
    IsElemSubmodel {z : ZFSet.{u} | z ∈ relConstructibleClass (a : ZFClass.{u}) ∧
        ∀ i, z ∈ X i}
      (relConstructibleClass (a : ZFClass.{u})) := by
  let Y : ZFClass.{u} :=
    {z : ZFSet.{u} | z ∈ relConstructibleClass (a : ZFClass.{u}) ∧ ∀ i, z ∈ X i}
  have hsub : Y ⊆ relConstructibleClass (a : ZFClass.{u}) := fun _ hz ↦ hz.1
  refine isElemSubmodel_of_tarskiVaught hsub fun {n} φ xs hex ↦ ?_
  let L := relConstructibleClass (a : ZFClass.{u})
  let xsL : Fin n → L := fun k ↦ ⟨(xs k).1, hsub (xs k).2⟩
  let S : Set L := {y | φ.Realize Empty.elim (Fin.snoc xsL y)}
  have hSne : S.Nonempty := hex
  let hwf := wellFounded_relConstructibleLT a
  let y0 := hwf.min S hSne
  have hy0 : φ.Realize Empty.elim (Fin.snoc xsL y0) := hwf.min_mem S hSne
  have hmin : ∀ z : L, φ.Realize Empty.elim (Fin.snoc xsL z) → ¬ relConstructibleLT a z.1 y0.1 :=
    fun z hz ↦ WellFounded.not_lt_min hwf S hz
  have hy0Y : y0.1 ∈ Y := by
    refine ⟨y0.2, fun i ↦ ?_⟩
    exact least_witness_mem_of_isElemSubmodel haL (hX i) (haX i) φ
      (fun k ↦ ⟨(xs k).1, (xs k).2.2 i⟩) hy0 hmin
  exact ⟨⟨y0.1, hy0Y⟩, hy0⟩

/-- Well-foundedness of restricted membership on any class `X`. -/
lemma wellFounded_subrel_elem (X : ZFClass.{u}) :
    WellFounded (Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X)) :=
  wellFounded_of_rel_imp_mem (f := Subtype.val) fun _ _ h ↦ h

/-- Local smallness of restricted membership on any class `X`. -/
lemma small_predecessors_subrel_elem (X : ZFClass.{u}) (x : X) :
    Small.{u} {y : X // Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X) y x} :=
  small_predecessors_of_injective_of_rel_imp_mem Subtype.val_injective (fun _ _ h ↦ h) x

/-- Extensionality of restricted membership on any elementary submodel `X ≺ M` of a transitive
class `M`. -/
lemma isExtensional_subrel_of_isElemSubmodel {X M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (hX : IsElemSubmodel X M) :
    Relation.IsExtensional (Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X)) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  let extF : Language.set.BoundedFormula Empty 2 :=
    (((lastVar 2).bdMem (liftT2 (lastVar 0))).iff ((lastVar 2).bdMem (liftT (lastVar 1)))).all
  have hXext : extF.Realize Empty.elim ![x, y] := by
    simp only [extF, realize_all, realize_iff, Term.realize_bdMem, ZFClass.relMap_memSymb,
      realize_liftT, realize_lastVar, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact fun z ↦ hxy z
  have hMext : extF.Realize Empty.elim
      (fun i ↦ (⟨(![x, y] i).1, hX.subset (![x, y] i).2⟩ : M)) :=
    (hX.realize_iff extF ![x, y]).mp hXext
  simp only [extF, realize_all, realize_iff, Term.realize_bdMem, ZFClass.relMap_memSymb,
    realize_liftT, realize_lastVar, Matrix.cons_val_zero, Matrix.cons_val_one] at hMext
  exact Subtype.ext (ZFSet.ext fun z ↦
    ⟨fun hzx ↦ (hMext ⟨z, hM.mem_of_mem (hX.subset x.2) hzx⟩).mp hzx,
     fun hzy ↦ (hMext ⟨z, hM.mem_of_mem (hX.subset y.2) hzy⟩).mpr hzy⟩)

/-- Mostowski collapse of an elementary submodel `X ≺ M` of an inner model fixes every element of
$V_\omega$ pointwise. -/
lemma mostowskiCollapse_eq_self_of_mem_vonNeumann_omega0 {X M : ZFClass.{u}} (hM : M.IsInnerModel)
    (hX : IsElemSubmodel X M)
    [WellFounded (Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X))]
    [∀ x : X, Small.{u} {y : X // Subrel (· ∈ ·) (· ∈ X) y x}]
    {z : ZFSet.{u}} (hz : z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})) (hzX : z ∈ X) :
    mostowskiCollapse.{u} (Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X)) ⟨z, hzX⟩ = z := by
  induction z using ZFSet.mem_wf.induction with
  | _ z ih =>
    ext w
    rw [mem_mostowskiCollapse_iff]
    constructor
    · rintro ⟨y, hyz, rfl⟩
      have hyV : y.1 ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) :=
        (isTransitive_vonNeumann _).mem_trans hyz hz
      rwa [ih y.1 hyz hyV y.2]
    · intro hwz
      have hwV : w ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) :=
        (isTransitive_vonNeumann _).mem_trans hwz hz
      have hwX : w ∈ X := vonNeumann_omega0_subset_of_isElemSubmodel hM hX hwV
      exact ⟨⟨w, hwX⟩, hwz, ih w hwz hwV hwX⟩

/-- Mostowski collapse of an elementary submodel `X ≺ M` of an inner model fixes every `S ∈ X`
with `S ⊆ V_ω`. -/
lemma mostowskiCollapse_eq_self_of_subset_vonNeumann_omega0 {X M : ZFClass.{u}}
    (hM : M.IsInnerModel) (hX : IsElemSubmodel X M)
    [WellFounded (Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X))]
    [∀ x : X, Small.{u} {y : X // Subrel (· ∈ ·) (· ∈ X) y x}]
    {S : ZFSet.{u}} (hSV : S ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u})) (hSX : S ∈ X) :
    mostowskiCollapse.{u} (Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X)) ⟨S, hSX⟩ = S := by
  ext w
  rw [mem_mostowskiCollapse_iff]
  constructor
  · rintro ⟨y, hyS, rfl⟩
    rwa [mostowskiCollapse_eq_self_of_mem_vonNeumann_omega0 hM hX (hSV hyS) y.2]
  · intro hwS
    have hwV := hSV hwS
    have hwX := vonNeumann_omega0_subset_of_isElemSubmodel hM hX hwV
    exact ⟨⟨w, hwX⟩, hwS, mostowskiCollapse_eq_self_of_mem_vonNeumann_omega0 hM hX hwV hwX⟩

/-- **Proper-class Mostowski collapse theorem for $L[a]$**: if `X ≺ L[a]` contains `a` (with
`a ⊆ V_ω`) and contains arbitrarily large ordinals, then the Mostowski collapse image of `X` is
identically `L[a]`. -/
theorem mostowskiImage_eq_relConstructibleClass {a : ZFSet.{u}}
    (haL : a ∈ relConstructibleClass (a : ZFClass.{u}))
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    {X : ZFClass.{u}} (hX : IsElemSubmodel X (relConstructibleClass (a : ZFClass.{u})))
    (haX : a ∈ X) (hunb : ∀ α : Ordinal.{u}, ∃ β ≥ α, β.toZFSet ∈ X)
    [WellFounded (Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X))]
    [∀ x : X, Small.{u} {y : X // Subrel (· ∈ ·) (· ∈ X) y x}] :
    mostowskiImage.{u} (Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X)) =
      relConstructibleClass (a : ZFClass.{u}) := by
  let L := relConstructibleClass (a : ZFClass.{u})
  have hL : L.IsInnerModel := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  let r := Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X)
  let N := mostowskiImage.{u} r
  have hNtrans : N.IsTransitiveClass := isTransitiveClass_mostowskiImage r
  have hext : Relation.IsExtensional r :=
    isExtensional_subrel_of_isElemSubmodel hL.isTransitiveClass hX
  have hNL : ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (xs : Fin n → X),
      φ.Realize Empty.elim (fun i ↦ @mostowskiRelIso.{u} X r _ _ hext (xs i)) ↔
        φ.Realize Empty.elim (fun i ↦ (⟨(xs i).1, hX.subset (xs i).2⟩ : L)) := by
    intro n φ xs
    have h1 := @realize_boundedFormula_mostowskiCollapse_iff.{u} X r _ _ hext Empty n φ
      Empty.elim xs
    have hcomp : @mostowskiRelIso.{u} X r _ _ hext ∘ Empty.elim = Empty.elim :=
      funext fun e ↦ e.elim
    rw [hcomp] at h1
    exact h1.trans (hX.realize_iff φ xs)
  have hwX : ZFSet.omega ∈ X := omega_mem_of_isElemSubmodel hL hX
  have hwV : (ZFSet.omega : ZFSet.{u}) ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
    intro z hz
    rw [omega_eq_toZFSet_omega0] at hz
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact toZFSet_mem_vonNeumann_iff.mpr hα
  have hca : mostowskiCollapse.{u} r ⟨a, haX⟩ = a :=
    mostowskiCollapse_eq_self_of_subset_vonNeumann_omega0 hL hX haV haX
  have hcw : mostowskiCollapse.{u} r ⟨ZFSet.omega, hwX⟩ = ZFSet.omega :=
    mostowskiCollapse_eq_self_of_subset_vonNeumann_omega0 hL hX hwV hwX
  have hord_collapse : ∀ x : X, (mostowskiCollapse.{u} r x).IsOrdinal ↔ x.1.IsOrdinal := by
    intro x
    have h1 := hNL (isOrdF (lastVar 0)) ![x]
    have hNabs := (isDelta0_isOrdF (lastVar (α := Empty) 0)).realize_subtype_iff
      hNtrans Empty.elim (fun i ↦ @mostowskiRelIso.{u} X r _ _ hext (![x] i))
    have hLabs := (isDelta0_isOrdF (lastVar (α := Empty) 0)).realize_subtype_iff
      hL.isTransitiveClass Empty.elim (fun i ↦ (⟨(![x] i).1, hX.subset (![x] i).2⟩ : L))
    rw [← hNabs, ← hLabs, realize_isOrdF_zfSet, realize_isOrdF_zfSet] at h1
    exact h1
  have hallOrd : ∀ γ : Ordinal.{u}, γ.toZFSet ∈ N := by
    intro γ
    by_contra hnot
    have hltγ : ∀ o : Ordinal.{u}, o.toZFSet ∈ N → o < γ := by
      intro o hoN
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
      · exact hnot hoN
      · exact hnot (hNtrans.mem_of_mem hoN (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))
    let f : {o : γ.ToType //
        (Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop) o).toZFSet ∈ N} →
        Ordinal.{u} := fun o ↦
      ((@mostowskiRelIso.{u} X r _ _ hext).symm ⟨_, o.2⟩).1.rank
    let α0 : Ordinal.{u} := ⨆ o, f o
    obtain ⟨β, hβge, hβX⟩ := hunb (α0 + 1)
    have hcOrd : (mostowskiCollapse.{u} r ⟨β.toZFSet, hβX⟩).IsOrdinal :=
      (hord_collapse ⟨β.toZFSet, hβX⟩).mpr (isOrdinal_toZFSet β)
    let o := (mostowskiCollapse.{u} r ⟨β.toZFSet, hβX⟩).rank
    have hoN : o.toZFSet ∈ N := by
      rw [hcOrd.toZFSet_rank_eq]; exact mostowskiCollapse_mem_mostowskiImage r _
    have hoLt : o < γ := hltγ o hoN
    obtain ⟨oT, hoT⟩ := Ordinal.typein_surj (· < · : γ.ToType → γ.ToType → Prop)
      (by rwa [Ordinal.type_toType])
    have hoTN : (Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop) oT).toZFSet ∈ N :=
      hoT.symm ▸ hoN
    have hfEq : f ⟨oT, hoTN⟩ = β := by
      have hsymm : (@mostowskiRelIso.{u} X r _ _ hext).symm ⟨_, hoTN⟩ = ⟨β.toZFSet, hβX⟩ := by
        apply (@mostowskiRelIso.{u} X r _ _ hext).injective
        apply Subtype.ext
        simp only [RelIso.apply_symm_apply, mostowskiRelIso_apply]
        rw [hoT, hcOrd.toZFSet_rank_eq]
      change ((@mostowskiRelIso.{u} X r _ _ hext).symm ⟨_, hoTN⟩).1.rank = β
      rw [hsymm, Ordinal.rank_toZFSet]
    have hle : β ≤ α0 := hfEq ▸ le_ciSup (Ordinal.bddAbove_iff_small.mpr (small_range f)) ⟨oT, hoTN⟩
    exact not_le_of_gt ((lt_add_one α0).trans_le hβge) hle
  ext z
  constructor
  · intro hzN
    obtain ⟨x, rfl⟩ := hzN
    let exF : Language.set.BoundedFormula Empty 3 :=
      (isLSeqF (lastVar 4) (liftT (lastVar 3)) (liftT4 (lastVar 0)) (liftT3 (lastVar 1)) ⊓
       inLSeqStageF (lastVar 4) (liftT (lastVar 3)) (liftT2 (lastVar 2))).ex.ex
    let aL : L := ⟨a, haL⟩
    let wL : L := ⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩
    let xL : L := ⟨x.1, hX.subset x.2⟩
    have hLsat : exF.Realize Empty.elim ![aL, wL, xL] := by
      obtain ⟨γ, hxγ⟩ := mem_relConstructibleClass_iff.mp (hX.subset x.2)
      simp only [exF, realize_ex]
      refine ⟨⟨(γ + 1).toZFSet, hL.toZFSet_mem (γ + 1)⟩,
        ⟨LSeq a (γ + 1), LSeq_mem_of_isInnerModel hL haL (γ + 1)⟩, ?_⟩
      have hΔ0 := (isDelta0_isLSeqF (lastVar (α := Empty) 4) (liftT (lastVar 3))
        (liftT4 (lastVar 0)) (liftT3 (lastVar 1))).inf
        (isDelta0_inLSeqStageF (lastVar (α := Empty) 4) (liftT (lastVar 3)) (liftT2 (lastVar 2)))
      rw [← hΔ0.realize_subtype_iff hL.isTransitiveClass]
      simp only [realize_inf]
      refine ⟨?_, ?_⟩
      · rw [realize_isLSeqF_zfSet _ _ _ _ _ _ rfl]
        exact ⟨γ + 1, rfl, rfl⟩
      · rw [realize_inLSeqStageF_LSeq _ _ _ _ _ a (γ + 1) rfl rfl]
        exact ⟨γ, lt_add_one γ, hxγ⟩
    have hNsat := (hNL exF ![(⟨a, haX⟩ : X), (⟨ZFSet.omega, hwX⟩ : X), x]).mpr (by
      convert hLsat using 1; ext i; fin_cases i <;> rfl)
    simp only [exF, realize_ex] at hNsat
    obtain ⟨βN, FN, hbody⟩ := hNsat
    have hΔ0 := (isDelta0_isLSeqF (lastVar (α := Empty) 4) (liftT (lastVar 3))
      (liftT4 (lastVar 0)) (liftT3 (lastVar 1))).inf
      (isDelta0_inLSeqStageF (lastVar (α := Empty) 4) (liftT (lastVar 3)) (liftT2 (lastVar 2)))
    rw [← hΔ0.realize_subtype_iff hNtrans] at hbody
    simp only [realize_inf] at hbody
    obtain ⟨hseq, hst⟩ := hbody
    rw [realize_isLSeqF_zfSet _ _ _ _ _ _ (by exact hcw)] at hseq
    obtain ⟨o, hβo, hFL⟩ := hseq
    have hβo' : βN.1 = o.toZFSet := hβo
    have hFL' : FN.1 = LSeq a o := by
      change FN.1 = LSeq (mostowskiCollapse.{u} r ⟨a, haX⟩) o at hFL
      rwa [hca] at hFL
    rw [realize_inLSeqStageF_LSeq _ _ _ _ _ a o (by exact hβo') (by exact hFL')] at hst
    obtain ⟨γ, _, hzγ⟩ := hst
    exact mem_relConstructibleClass_iff.mpr ⟨γ, hzγ⟩
  · intro hzL
    obtain ⟨γ, hzγ⟩ := mem_relConstructibleClass_iff.mp hzL
    let βN : N := ⟨(γ + 1).toZFSet, hallOrd (γ + 1)⟩
    let βX : X := (@mostowskiRelIso.{u} X r _ _ hext).symm βN
    have hβXeq : (@mostowskiRelIso.{u} X r _ _ hext) βX = βN :=
      (@mostowskiRelIso.{u} X r _ _ hext).apply_symm_apply βN
    have hβXval : mostowskiCollapse.{u} r βX = (γ + 1).toZFSet := congrArg Subtype.val hβXeq
    have hβXord : βX.1.IsOrdinal := (hord_collapse βX).mp (by
      rw [hβXval]; exact isOrdinal_toZFSet (γ + 1))
    let seqExF : Language.set.BoundedFormula Empty 3 :=
      (isLSeqF (lastVar 3) (liftT (lastVar 2)) (liftT3 (lastVar 0)) (liftT2 (lastVar 1))).ex
    let aL : L := ⟨a, haL⟩
    let wL : L := ⟨ZFSet.omega, hL.isRudimentaryClosed.omega_mem⟩
    let βL : L := ⟨βX.1, hX.subset βX.2⟩
    have hLsat : seqExF.Realize Empty.elim ![aL, wL, βL] := by
      simp only [seqExF, realize_ex]
      refine ⟨⟨LSeq a βX.1.rank, LSeq_mem_of_isInnerModel hL haL βX.1.rank⟩, ?_⟩
      have hΔ0 := isDelta0_isLSeqF (lastVar (α := Empty) 3) (liftT (lastVar 2))
        (liftT3 (lastVar 0)) (liftT2 (lastVar 1))
      rw [← hΔ0.realize_subtype_iff hL.isTransitiveClass]
      rw [realize_isLSeqF_zfSet _ _ _ _ _ _ rfl]
      exact ⟨βX.1.rank, hβXord.toZFSet_rank_eq.symm, rfl⟩
    have hNsat := (hNL seqExF ![(⟨a, haX⟩ : X), (⟨ZFSet.omega, hwX⟩ : X), βX]).mpr (by
      convert hLsat using 1; ext i; fin_cases i <;> rfl)
    simp only [seqExF, realize_ex] at hNsat
    obtain ⟨FN, hFN⟩ := hNsat
    have hΔ0 := isDelta0_isLSeqF (lastVar (α := Empty) 3) (liftT (lastVar 2))
      (liftT3 (lastVar 0)) (liftT2 (lastVar 1))
    rw [← hΔ0.realize_subtype_iff hNtrans] at hFN
    rw [realize_isLSeqF_zfSet _ _ _ _ _ _ (by exact hcw)] at hFN
    obtain ⟨o, hβo, hFL⟩ := hFN
    have hβo' : (γ + 1).toZFSet = o.toZFSet := by
      change mostowskiCollapse.{u} r βX = o.toZFSet at hβo
      exact hβXval.symm.trans hβo
    have hoEq : o = γ + 1 := (Ordinal.toZFSet_injective hβo').symm
    have hFL' : FN.1 = LSeq a (γ + 1) := by
      change FN.1 = LSeq (mostowskiCollapse.{u} r ⟨a, haX⟩) o at hFL
      rwa [hca, hoEq] at hFL
    have hFmem : LSeq a (γ + 1) ∈ N := hFL' ▸ FN.2
    have hpair : pair γ.toZFSet (stageEntry a γ) ∈ LSeq a (γ + 1) :=
      pair_toZFSet_mem_LSeq_iff.mpr ⟨lt_add_one γ, rfl⟩
    have hpmem : pair γ.toZFSet (stageEntry a γ) ∈ N := hNtrans.mem_of_mem hFmem hpair
    have hEmem : stageEntry a γ ∈ N :=
      hNtrans.mem_of_mem
        (hNtrans.mem_of_mem hpmem (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl))))
        (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl)))
    obtain ⟨aux, hst⟩ := stageEntry_eq_pair a γ
    have hLmem : relConstructibleStage (a : ZFClass.{u}) γ ∈ N :=
      hNtrans.mem_of_mem (hNtrans.mem_of_mem (hst ▸ hEmem) (mem_insert_iff.mpr (Or.inl rfl)))
        (mem_singleton.mpr rfl)
    exact hNtrans.mem_of_mem hLmem hzγ

end ZFClass

/-! ### Section 2: Canonical enumeration of $V_\omega$ (`eVOmega`, `enumVOmega`) -/

namespace ZFSet

section EnumVOmega

/-- Strict well-ordering on `vonNeumann ω` given by `relStageOrder ∅ ω`. -/
def vOmegaLT (x y : {z : ZFSet.{u} // z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})}) : Prop :=
  pair x.1 y.1 ∈ relStageOrder (∅ : ZFSet.{u}) Ordinal.omega0

private lemma vOmegaLT_irrefl
    (x : {z : ZFSet.{u} // z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})}) :
    ¬ vOmegaLT x x := by
  have hW := isStrictWellOrderOn_relStageOrder (∅ : ZFSet.{u}) Ordinal.omega0
  rw [relConstructibleStage_omega0] at hW
  exact hW.2.1 x.1 x.2

private lemma vOmegaLT_trans
    {x y z : {w : ZFSet.{u} // w ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})}}
    (h1 : vOmegaLT x y) (h2 : vOmegaLT y z) : vOmegaLT x z := by
  have hW := isStrictWellOrderOn_relStageOrder (∅ : ZFSet.{u}) Ordinal.omega0
  rw [relConstructibleStage_omega0] at hW
  exact hW.2.2.1 x.1 x.2 y.1 y.2 z.1 z.2 h1 h2

private lemma vOmegaLT_trichotomous
    (x y : {z : ZFSet.{u} // z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})}) :
    vOmegaLT x y ∨ x = y ∨ vOmegaLT y x := by
  have hW := isStrictWellOrderOn_relStageOrder (∅ : ZFSet.{u}) Ordinal.omega0
  rw [relConstructibleStage_omega0] at hW
  rcases hW.2.2.2.1 x.1 x.2 y.1 y.2 with hEq | h1 | h2
  · exact Or.inr (Or.inl (Subtype.ext hEq))
  · exact Or.inl h1
  · exact Or.inr (Or.inr h2)

/-- The relation `vOmegaLT` induced by `relStageOrder ∅ ω` is a strict well-order on
`vonNeumann ω`. -/
instance isWellOrder_vOmegaLT :
    IsWellOrder {z : ZFSet.{u} // z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})} vOmegaLT := by
  have hW := isStrictWellOrderOn_relStageOrder (∅ : ZFSet.{u}) Ordinal.omega0
  rw [relConstructibleStage_omega0] at hW
  exact
    { trichotomous := fun x y h1 h2 ↦ by
        rcases vOmegaLT_trichotomous x y with h | h | h
        · exact (h1 h).elim
        · exact h
        · exact (h2 h).elim
      wf := hW.2.2.2.2 }

/-- The canonical well-ordering `vOmegaLT` on `vonNeumann ω` has order type `ω`. -/
lemma type_vOmegaLT_eq_omega0 :
    Ordinal.type (vOmegaLT.{u}) = (Ordinal.omega0 : Ordinal.{u + 1}) := by
  have hfin : ∀ n : ℕ, (vonNeumann (n : Ordinal.{u}) : Set ZFSet.{u}).Finite := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, vonNeumann_add_one]
      refine Set.Finite.of_finite_image (f := fun y : ZFSet.{u} ↦ (y : Set ZFSet.{u}))
        (ih.powerset.subset ?_) (fun a _ b _ hab ↦ ZFSet.ext fun z ↦ Set.ext_iff.mp hab z)
      rintro _ ⟨y, hy, rfl⟩ z hz; exact ZFSet.mem_powerset.mp hy hz
  have hlt_omega : ∀ x : {z : ZFSet.{u} // z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})},
      Ordinal.typein vOmegaLT.{u} x < (Ordinal.omega0 : Ordinal.{u + 1}) := by
    intro x
    by_contra hge
    have hle : (Ordinal.omega0 : Ordinal.{u + 1}) ≤ Ordinal.typein vOmegaLT.{u} x := not_lt.mp hge
    have hxmem :
        x.1 ∈ ZFSet.iUnion (fun γ : Set.Iio (Ordinal.omega0 : Ordinal.{u}) ↦ vonNeumann γ.1) :=
      (vonNeumann_of_isSuccPrelimit Ordinal.isSuccLimit_omega0.isSuccPrelimit) ▸ x.2
    obtain ⟨⟨α, hα⟩, hxα⟩ := ZFSet.mem_iUnion.mp hxmem
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    have hpred : ∀ y, vOmegaLT y x → y.1 ∈ vonNeumann (n : Ordinal.{u}) := by
      intro y hyx
      by_contra hyn
      have hxy : vOmegaLT x y :=
        relStageOrder_lt_of_mem_not_mem ∅ (Ordinal.lt_omega0.mpr ⟨n, rfl⟩)
          (by rw [relConstructibleStage_natCast]; exact hxα)
          (by rw [relConstructibleStage_omega0]; exact y.2)
          (by rw [relConstructibleStage_natCast]; exact hyn)
      exact vOmegaLT_irrefl x (vOmegaLT_trans hxy hyx)
    have hex : ∀ k : ℕ, ∃ y, Ordinal.typein vOmegaLT.{u} y = (k : Ordinal.{u + 1}) := fun k ↦
      Ordinal.typein_surj vOmegaLT.{u}
        (((Ordinal.lt_omega0.mpr ⟨k, rfl⟩).trans_le hle).trans (Ordinal.typein_lt_type _ x))
    let f : ℕ → {z : ZFSet.{u} // z ∈ vonNeumann (n : Ordinal.{u})} := fun k ↦
      let y := Classical.choose (hex k)
      have hy : Ordinal.typein vOmegaLT.{u} y = (k : Ordinal.{u + 1}) :=
        Classical.choose_spec (hex k)
      have hyx : vOmegaLT y x :=
        (Ordinal.typein_lt_typein vOmegaLT.{u}).mp (by
          rw [hy]; exact (Ordinal.lt_omega0.mpr ⟨k, rfl⟩).trans_le hle)
      ⟨y.1, hpred y hyx⟩
    have hfinj : Function.Injective f := by
      intro k1 k2 hEq
      have hy1 := Classical.choose_spec (hex k1)
      have hy2 := Classical.choose_spec (hex k2)
      have hval : (f k1).1 = (f k2).1 := congrArg Subtype.val hEq
      have hsub : Classical.choose (hex k1) = Classical.choose (hex k2) := Subtype.ext hval
      exact Nat.cast_injective (hy1.symm.trans (hsub ▸ hy2))
    exact (Infinite.of_injective f hfinj).not_finite (hfin n).to_subtype
  refine le_antisymm ?_ ?_
  · by_contra hgt
    obtain ⟨x, hx⟩ := Ordinal.typein_surj vOmegaLT.{u} (not_le.mp hgt)
    exact (hlt_omega x).ne hx
  · by_contra hlt
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (not_le.mp hlt)
    let g : ℕ → Fin m := fun k ↦
      let y : {z : ZFSet.{u} // z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})} :=
        ⟨(k : Ordinal.{u}).toZFSet, toZFSet_mem_vonNeumann_iff.mpr (Ordinal.lt_omega0.mpr ⟨k, rfl⟩)⟩
      have hltm : Ordinal.typein vOmegaLT.{u} y < (m : Ordinal.{u + 1}) :=
        hm ▸ Ordinal.typein_lt_type vOmegaLT.{u} y
      ⟨Classical.choose (Ordinal.lt_omega0.mp (hltm.trans (Ordinal.lt_omega0.mpr ⟨m, rfl⟩))), by
        have hspec := Classical.choose_spec
          (Ordinal.lt_omega0.mp (hltm.trans (Ordinal.lt_omega0.mpr ⟨m, rfl⟩)))
        exact Nat.cast_lt.mp (hspec.symm ▸ hltm)⟩
    have hginj : Function.Injective g := by
      intro k1 k2 hEq
      have hk1 := Classical.choose_spec (Ordinal.lt_omega0.mp
        ((hm ▸ Ordinal.typein_lt_type vOmegaLT.{u}
          ⟨(k1 : Ordinal.{u}).toZFSet,
            toZFSet_mem_vonNeumann_iff.mpr (Ordinal.lt_omega0.mpr ⟨k1, rfl⟩)⟩).trans
          (Ordinal.lt_omega0.mpr ⟨m, rfl⟩)))
      have hk2 := Classical.choose_spec (Ordinal.lt_omega0.mp
        ((hm ▸ Ordinal.typein_lt_type vOmegaLT.{u}
          ⟨(k2 : Ordinal.{u}).toZFSet,
            toZFSet_mem_vonNeumann_iff.mpr (Ordinal.lt_omega0.mpr ⟨k2, rfl⟩)⟩).trans
          (Ordinal.lt_omega0.mpr ⟨m, rfl⟩)))
      have hval : (g k1).1 = (g k2).1 := congrArg Fin.val hEq
      have hty : Ordinal.typein vOmegaLT.{u}
          ⟨(k1 : Ordinal.{u}).toZFSet,
            toZFSet_mem_vonNeumann_iff.mpr (Ordinal.lt_omega0.mpr ⟨k1, rfl⟩)⟩ =
          Ordinal.typein vOmegaLT.{u}
          ⟨(k2 : Ordinal.{u}).toZFSet,
            toZFSet_mem_vonNeumann_iff.mpr (Ordinal.lt_omega0.mpr ⟨k2, rfl⟩)⟩ :=
        hk1.trans ((congrArg Nat.cast hval).trans hk2.symm)
      have hsub := (Ordinal.typein_inj vOmegaLT.{u}).mp hty
      exact Nat.cast_injective (Ordinal.toZFSet_injective (congrArg Subtype.val hsub))
    exact (Infinite.of_injective g hginj).not_finite inferInstance

/-- Canonical bijection `ℕ ≃ {z // z ∈ vonNeumann ω}` ordered by `relStageOrder ∅ ω`. -/
noncomputable def eVOmega :
    ℕ ≃ {z : ZFSet.{u} // z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})} :=
  let toFun : ℕ → {z : ZFSet.{u} // z ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})} := fun n ↦
    Classical.choose (Ordinal.typein_surj vOmegaLT.{u}
      (type_vOmegaLT_eq_omega0.{u}.symm ▸ (Ordinal.lt_omega0.mpr ⟨n, rfl⟩)))
  Equiv.ofBijective toFun ⟨
    fun n1 n2 hEq ↦ by
      have h1 := Classical.choose_spec (Ordinal.typein_surj vOmegaLT.{u}
        (type_vOmegaLT_eq_omega0.{u}.symm ▸ (Ordinal.lt_omega0.mpr ⟨n1, rfl⟩)))
      have h2 := Classical.choose_spec (Ordinal.typein_surj vOmegaLT.{u}
        (type_vOmegaLT_eq_omega0.{u}.symm ▸ (Ordinal.lt_omega0.mpr ⟨n2, rfl⟩)))
      exact Nat.cast_injective
        (h1.symm.trans ((congrArg (Ordinal.typein vOmegaLT.{u}) hEq).trans h2)),
    fun x ↦ by
      have hxlt : Ordinal.typein vOmegaLT.{u} x < (Ordinal.omega0 : Ordinal.{u + 1}) :=
        type_vOmegaLT_eq_omega0.{u} ▸ Ordinal.typein_lt_type vOmegaLT.{u} x
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hxlt
      refine ⟨n, ?_⟩
      have h1 := Classical.choose_spec (Ordinal.typein_surj vOmegaLT.{u}
        (type_vOmegaLT_eq_omega0.{u}.symm ▸ (Ordinal.lt_omega0.mpr ⟨n, rfl⟩)))
      exact (Ordinal.typein_inj vOmegaLT.{u}).mp (h1.trans hn.symm)⟩

lemma typein_eVOmega (n : ℕ) :
    Ordinal.typein vOmegaLT.{u} (eVOmega.{u} n) = (n : Ordinal.{u + 1}) :=
  Classical.choose_spec (Ordinal.typein_surj vOmegaLT.{u}
    (type_vOmegaLT_eq_omega0.{u}.symm ▸ (Ordinal.lt_omega0.mpr ⟨n, rfl⟩)))

lemma vOmegaLT_eVOmega_iff {i j : ℕ} :
    vOmegaLT (eVOmega.{u} i) (eVOmega.{u} j) ↔ i < j := by
  rw [← Ordinal.typein_lt_typein vOmegaLT.{u}, typein_eVOmega, typein_eVOmega, Nat.cast_lt]

/-- Graph `{ pair (zfNat n) (eVOmega n).1 | n : ℕ }` inside `prod omega (vonNeumann ω)`. -/
noncomputable def enumVOmega : ZFSet.{u} :=
  mkFnNat fun n ↦ (eVOmega.{u} n).1

lemma pair_mem_enumVOmega_iff {k x : ZFSet.{u}} :
    pair k x ∈ enumVOmega.{u} ↔ ∃ n : ℕ, k = zfNat n ∧ x = (eVOmega.{u} n).1 := by
  rw [enumVOmega, mem_mkFnNat_iff]
  constructor
  · rintro ⟨n, hp⟩; obtain ⟨rfl, rfl⟩ := pair_inj.mp hp; exact ⟨n, rfl, rfl⟩
  · rintro ⟨n, rfl, rfl⟩; exact ⟨n, rfl⟩

/-- Every inner model contains the canonical enumeration `enumVOmega` of $V_\omega$. -/
theorem enumVOmega_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) :
    enumVOmega.{u} ∈ M := by
  have h0 := hM.isRudimentaryClosed.empty_mem
  have hVω : vonNeumann (Ordinal.omega0 : Ordinal.{u}) ∈ M := by
    have h0c : ((∅ : ZFSet.{u}) : ZFClass.{u}) = ∅ := by ext x; simp
    rw [← relConstructibleStage_omega0 (∅ : ZFClass.{u}), ← h0c]
    exact (stage_and_LSeq_mem_of_isInnerModel hM h0 Ordinal.omega0).1
  have hW : relStageOrder (∅ : ZFSet.{u}) Ordinal.omega0 ∈ M :=
    relStageOrder_mem_of_isInnerModel hM h0 Ordinal.omega0
  have hprod : prod ZFSet.omega (vonNeumann (Ordinal.omega0 : Ordinal.{u})) ∈ M :=
    hM.isRudimentaryClosed.prod_mem hM.isRudimentaryClosed.omega_mem hVω
  have hprefix_mem_Vω : ∀ n : ℕ, mkFnPrefix n (fun i ↦ (eVOmega.{u} i).1) ∈
      vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
    intro n
    induction n with
    | zero =>
      have hEq : mkFnPrefix 0 (fun i ↦ (eVOmega.{u} i).1) = ∅ := by
        ext p; simp [mem_mkFnPrefix_iff]
      rw [hEq, mem_vonNeumann, rank_empty]; exact Ordinal.omega0_pos
    | succ n ih =>
      have hEq : mkFnPrefix (n + 1) (fun i ↦ (eVOmega.{u} i).1) =
          insert (pair (zfNat n) (eVOmega.{u} n).1) (mkFnPrefix n (fun i ↦ (eVOmega.{u} i).1)) := by
        ext p
        simp only [mem_mkFnPrefix_iff, mem_insert_iff]
        constructor
        · rintro ⟨k, hk, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact Or.inr ⟨k, hlt, rfl⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact ⟨n, Nat.lt_succ_self n, rfl⟩
          · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      rw [hEq]
      have hnV : zfNat.{u} n ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) :=
        toZFSet_mem_vonNeumann_iff.mpr (Ordinal.lt_omega0.mpr ⟨n, rfl⟩)
      have hpV : pair (zfNat.{u} n) (eVOmega.{u} n).1 ∈
          vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
        have hpr := prod_mem_vonNeumann_of_isSuccLimit Ordinal.isSuccLimit_omega0
          (mem_vonNeumann.mpr (by
            rw [rank_singleton]; exact Ordinal.isSuccLimit_omega0.succ_lt (mem_vonNeumann.mp hnV)))
          (mem_vonNeumann.mpr (by
            rw [rank_singleton]; exact Ordinal.isSuccLimit_omega0.succ_lt
              (mem_vonNeumann.mp (eVOmega.{u} n).2)))
        exact (isTransitive_vonNeumann _).mem_trans
          (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl, mem_singleton.mpr rfl⟩) hpr
      rw [mem_vonNeumann] at hpV ih ⊢
      rw [rank_insert]
      exact max_lt (Ordinal.isSuccLimit_omega0.succ_lt hpV) ih
  let VM : M := ⟨vonNeumann (Ordinal.omega0 : Ordinal.{u}), hVω⟩
  let WM : M := ⟨relStageOrder (∅ : ZFSet.{u}) Ordinal.omega0, hW⟩
  let tV {m : ℕ} : Language.set.Term (M ⊕ Fin m) := Term.var (Sum.inl VM)
  let tW {m : ℕ} : Language.set.Term (M ⊕ Fin m) := Term.var (Sum.inl WM)
  let φ : Language.set.BoundedFormula M 1 :=
    bdExPair (lastVar 0) (
      bdEx tV (
        isFnF (lastVar 3) (liftT2 (lastVar 1)) ⊓
        bdAll tV (
          (isPairMemF (lastVar 4) (liftT2 (lastVar 2)) tW).iff
            (bdEx (liftT3 (lastVar 1)) (isPairMemF (lastVar 5) (liftT (lastVar 4))
              (liftT2 (lastVar 3))))) ⊓
        bdAll (liftT2 (lastVar 1)) (
          bdAll (liftT3 (lastVar 1)) (
            ((liftT (lastVar 4)).bdMem (lastVar 5)).imp (
              bdAllApp (liftT2 (lastVar 3)) (liftT (lastVar 4)) (
                bdAllApp (liftT3 (lastVar 3)) (liftT (lastVar 5)) (
                  isPairMemF (liftT (lastVar 6)) (lastVar 7) tW)))))))
  have hΔ0 : φ.IsDelta0 :=
    isDelta0_bdExPair _ (IsDelta0.bdEx _
      (((isDelta0_isFnF _ _).inf
        (IsDelta0.bdAll _ ((isDelta0_isPairMemF _ _ _).iff
          (IsDelta0.bdEx _ (isDelta0_isPairMemF _ _ _))))).inf
        (IsDelta0.bdAll _ (IsDelta0.bdAll _ ((IsDelta0.mem _ _).imp
          (isDelta0_bdAllApp _ _ (isDelta0_bdAllApp _ _ (isDelta0_isPairMemF _ _ _))))))))
  have hEq : enumVOmega.{u} =
      (prod ZFSet.omega (vonNeumann (Ordinal.omega0 : Ordinal.{u}))).sep
        (fun p ↦ φ.Realize Subtype.val ![p]) := by
    ext p
    rw [mem_sep]
    have hlv0 : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![p]) = p := rfl
    simp only [φ, tV, tW, realize_bdExPair_zfSet, realize_bdEx, realize_inf, realize_isFnF_zfSet,
      realize_bdAll, realize_iff, realize_isPairMemF_zfSet, realize_imp, realize_bdAllApp_zfSet,
      Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Term.realize_var, Sum.elim_inl, realize_liftT, realize_lastVar, hlv0]
    constructor
    · intro hp
      obtain ⟨n, rfl⟩ := mem_mkFnNat_iff.mp hp
      refine ⟨pair_mem_prod.mpr ⟨zfNat_mem_omega n, (eVOmega.{u} n).2⟩,
        zfNat n, (eVOmega.{u} n).1, rfl,
        mkFnPrefix n (fun i ↦ (eVOmega.{u} i).1), hprefix_mem_Vω n, ?_, ?_⟩
      · refine ⟨isFn_mkFnPrefix n _, fun y hy ↦ ?_⟩
        constructor
        · intro hlt
          have hlt' : vOmegaLT ⟨y, hy⟩ (eVOmega.{u} n) := hlt
          let k := (eVOmega.{u}).symm ⟨y, hy⟩
          have hk : k < n := by
            have h1 : vOmegaLT (eVOmega.{u} k) (eVOmega.{u} n) := by simpa [k] using hlt'
            exact vOmegaLT_eVOmega_iff.mp h1
          refine ⟨zfNat k, zfNat_mem_zfNat_iff.mpr hk, ?_⟩
          rw [pair_mem_mkFnPrefix_iff]
          exact ⟨hk, by simp [k]⟩
        · rintro ⟨i, hi, hmem⟩
          obtain ⟨k, hk, rfl⟩ := mem_zfNat_iff.mp hi
          rw [pair_mem_mkFnPrefix_iff] at hmem
          have hlt : vOmegaLT (eVOmega.{u} k) (eVOmega.{u} n) := vOmegaLT_eVOmega_iff.mpr hk
          rw [vOmegaLT] at hlt
          rwa [← hmem.2] at hlt
      · intro i hi j hj hij u hu v hv
        obtain ⟨ki, hki, rfl⟩ := mem_zfNat_iff.mp hi
        obtain ⟨kj, hkj, rfl⟩ := mem_zfNat_iff.mp hj
        have hkij : ki < kj := zfNat_mem_zfNat_iff.mp hij
        rw [pair_mem_mkFnPrefix_iff] at hu hv
        rw [hu.2, hv.2]
        exact vOmegaLT_eVOmega_iff.mpr hkij
    · rintro ⟨hpr, k, x, rfl, f, hfV, ⟨hfn, hsurj⟩, hmono⟩
      obtain ⟨hkω, hxV⟩ := pair_mem_prod.mp hpr
      obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfNat.mp hkω
      rw [pair_mem_enumVOmega_iff]
      refine ⟨n, rfl, ?_⟩
      have htrV := isTransitive_vonNeumann (Ordinal.omega0 : Ordinal.{u})
      have hmemV : ∀ i u, pair i u ∈ f → u ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
        intro i u hiu
        have hpV := htrV.mem_trans hiu hfV
        have hupV := htrV.mem_trans (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl))) hpV
        exact htrV.mem_trans (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl))) hupV
      have hval : ∀ i < n, ∀ u, pair (zfNat i) u ∈ f → u = (eVOmega.{u} i).1 := by
        intro i
        induction i using Nat.strongRecOn with
        | ind i ih =>
          intro hin u hu
          have huV : u ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u}) := hmemV _ _ hu
          have hux : vOmegaLT ⟨u, huV⟩ ⟨x, hxV⟩ :=
            (hsurj u huV).mpr ⟨zfNat i, zfNat_mem_zfNat_iff.mpr hin, hu⟩
          have hpred_u : ∀ y (hy : y ∈ vonNeumann (Ordinal.omega0 : Ordinal.{u})),
              vOmegaLT ⟨y, hy⟩ ⟨u, huV⟩ ↔ ∃ j < i, y = (eVOmega.{u} j).1 := by
            intro y hy
            constructor
            · intro hyu
              have hyx : vOmegaLT ⟨y, hy⟩ ⟨x, hxV⟩ := vOmegaLT_trans hyu hux
              obtain ⟨j0, hj0, hj0f⟩ := (hsurj y hy).mp hyx
              obtain ⟨j, hjn, rfl⟩ := mem_zfNat_iff.mp hj0
              have hji : j < i := by
                rcases lt_trichotomy j i with hlt | rfl | hgt
                · exact hlt
                · have hEq : y = u :=
                    hfn.2.2 _ (zfNat_mem_zfNat_iff.mpr hin) _ _ hj0f hu
                  exact (vOmegaLT_irrefl ⟨u, huV⟩ (hEq ▸ hyu)).elim
                · have huy : vOmegaLT ⟨u, huV⟩ ⟨y, hy⟩ :=
                    hmono _ (zfNat_mem_zfNat_iff.mpr hin) _ (zfNat_mem_zfNat_iff.mpr hjn)
                      (zfNat_mem_zfNat_iff.mpr hgt) u hu y hj0f
                  exact (vOmegaLT_irrefl ⟨y, hy⟩ (vOmegaLT_trans hyu huy)).elim
              exact ⟨j, hji, ih j hji (hji.trans hin) y hj0f⟩
            · rintro ⟨j, hji, rfl⟩
              obtain ⟨v, hv⟩ := hfn.2.1 _ (zfNat_mem_zfNat_iff.mpr (hji.trans hin))
              have hvEq : v = (eVOmega.{u} j).1 := ih j hji (hji.trans hin) v hv
              exact hmono _ (zfNat_mem_zfNat_iff.mpr (hji.trans hin)) _
                (zfNat_mem_zfNat_iff.mpr hin) (zfNat_mem_zfNat_iff.mpr hji)
                (eVOmega.{u} j).1 (hvEq ▸ hv) u hu
          rcases vOmegaLT_trichotomous ⟨u, huV⟩ (eVOmega.{u} i) with hlt | hEq | hgt
          · let j := (eVOmega.{u}).symm ⟨u, huV⟩
            have hji : j < i := by
              have h1 : vOmegaLT (eVOmega.{u} j) (eVOmega.{u} i) := by simpa [j] using hlt
              exact vOmegaLT_eVOmega_iff.mp h1
            have huEq : u = (eVOmega.{u} j).1 := by simp [j]
            exact (vOmegaLT_irrefl ⟨u, huV⟩ ((hpred_u u huV).mpr ⟨j, hji, huEq⟩)).elim
          · exact congrArg Subtype.val hEq
          · obtain ⟨j, hji, hEq⟩ := (hpred_u (eVOmega.{u} i).1 (eVOmega.{u} i).2).mp hgt
            have hij : i = j := eVOmega.{u}.injective (Subtype.ext hEq)
            exact (hji.ne hij.symm).elim
      rcases vOmegaLT_trichotomous ⟨x, hxV⟩ (eVOmega.{u} n) with hlt | hEq | hgt
      · let i := (eVOmega.{u}).symm ⟨x, hxV⟩
        have hin : i < n := by
          have h1 : vOmegaLT (eVOmega.{u} i) (eVOmega.{u} n) := by simpa [i] using hlt
          exact vOmegaLT_eVOmega_iff.mp h1
        have hxEq : x = (eVOmega.{u} i).1 := by simp [i]
        obtain ⟨u, hu⟩ := hfn.2.1 _ (zfNat_mem_zfNat_iff.mpr hin)
        have huEq : u = x := (hval i hin u hu).trans hxEq.symm
        have hxx : vOmegaLT ⟨x, hxV⟩ ⟨x, hxV⟩ :=
          (hsurj x hxV).mpr ⟨zfNat i, zfNat_mem_zfNat_iff.mpr hin, huEq ▸ hu⟩
        exact (vOmegaLT_irrefl ⟨x, hxV⟩ hxx).elim
      · exact congrArg Subtype.val hEq
      · obtain ⟨i0, hi0, hi0f⟩ := (hsurj (eVOmega.{u} n).1 (eVOmega.{u} n).2).mp hgt
        obtain ⟨i, hin, rfl⟩ := mem_zfNat_iff.mp hi0
        have hEq := hval i hin (eVOmega.{u} n).1 hi0f
        have hni : n = i := eVOmega.{u}.injective (Subtype.ext hEq)
        exact (hin.ne hni.symm).elim
  rw [hEq]
  exact hM.sep_of_delta0 hprod φ hΔ0

end EnumVOmega

end ZFSet

end
