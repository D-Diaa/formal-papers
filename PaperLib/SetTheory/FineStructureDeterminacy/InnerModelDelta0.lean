module

public import PaperLib.SetTheory.FineStructureDeterminacy.RelDefinableOrder
public import PaperLib.SetTheory.InnerModel.Basic

/-!
# Inner-Model $\Delta_0$ Toolkit and Basic Coding Formulas

This module establishes:
1. Generic inner-model membership and finite-recursion theorems
   (`ZFClass.IsInnerModel.mem_of_formula`, `ZFClass.IsInnerModel.mem_of_delta0`,
   `ZFClass.IsInnerModel.mkFnPrefix_mem`, `ZFClass.IsInnerModel.mkFnNat_mem_of_prefix_delta0`,
   `ZFClass.IsInnerModel.iUnion_mem_of_mkFnNat`).
2. Additional $\Delta_0$ combinators (`liftT2`, `liftT3`, `liftT4`, `isNatConstF`, `bdExSUnion2`,
   `bdExSUnion3`, `isCodeQuadF`, `bdExQuad`, `hasArityF`, `isPairDomMemF`, `isEmptyTupleSetF`,
   `isSingletonPairEmptyMemF`, `hasQuadInF`, `hasQuadEmptyInF`, `hasQuadZeroInF`).
3. $\Delta_0$ characterizations and inner-model membership for `powSeq t`, `termsSet t`,
   `IsTerm`, and `TermEval`.

## Main declarations
* `ZFClass.IsInnerModel.mem_of_formula`, `ZFClass.IsInnerModel.mem_of_delta0`,
  `ZFClass.IsInnerModel.sep_of_delta0`, `ZFClass.IsInnerModel.mkFnPrefix_mem`,
  `ZFClass.IsInnerModel.mkFnNat_mem_of_prefix_delta0`, `ZFClass.IsInnerModel.iUnion_mem_of_mkFnNat`.
* `ZFSet.liftT2`, `ZFSet.liftT3`, `ZFSet.liftT4`, `ZFSet.isNatConstF`, `ZFSet.bdExSUnion2`,
  `ZFSet.bdExSUnion3`, `ZFSet.isCodeQuadF`, `ZFSet.bdExQuad`, `ZFSet.hasArityF`,
  `ZFSet.isPairDomMemF`, `ZFSet.isEmptyTupleSetF`, `ZFSet.isSingletonPairEmptyMemF`,
  `ZFSet.hasQuadInF`, `ZFSet.hasQuadEmptyInF`, `ZFSet.hasQuadZeroInF`.
* `ZFSet.isPowStepF`, `ZFSet.isPowSeqF`, `ZFSet.IsPowSeq`, `ZFSet.tuplePower_mem_of_isInnerModel`,
  `ZFSet.powSeq_mem_of_isInnerModel`, `ZFSet.isTermsSetMemF`, `ZFSet.isTermsSetF`,
  `ZFSet.termsSet_mem_of_isInnerModel`, `ZFSet.isTermF`, `ZFSet.termEvalF`.
-/

@[expose] public section

open FirstOrder Language FirstOrder.Language.BoundedFormula

universe u

/-! ### Generic inner-model membership and finite-recursion toolkit -/

namespace ZFClass

variable {M : ZFClass.{u}}

lemma comp_snoc {α β : Type*} {n : ℕ} (f : α → β) (xs : Fin n → α) (a : α) :
    f ∘ Fin.snoc xs a = Fin.snoc (f ∘ xs) (f a) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

lemma comp_finOne {α β : Type*} (f : α → β) (a : α) :
    f ∘ ![a] = ![f a] := by
  ext i; fin_cases i; rfl

lemma realize_liftAt_three_zero {α : Type*} (φ : Language.set.BoundedFormula α 2)
    (v : α → ZFSet.{u}) (xs : Fin 3 → ZFSet.{u}) (a b : ZFSet.{u}) :
    (φ.liftAt 3 0).Realize v (Fin.snoc (Fin.snoc xs a) b) ↔ φ.Realize v ![a, b] := by
  have h := BoundedFormula.realize_liftAt (L := Language.set) (M := ZFSet.{u}) (n := 2)
    (n' := 3) (m := 0) (Nat.zero_le 2) (φ := φ) (v := v) (xs := Fin.snoc (Fin.snoc xs a) b)
  rw [h]
  refine iff_of_eq (congrArg (BoundedFormula.Realize φ v) ?_)
  ext i; fin_cases i <;> simp [Fin.snoc]

/-- Any set `s ⊆ M` definable over `(M, ∈)` by a `Language.set.BoundedFormula M 1` belongs to `M`.
-/
theorem IsInnerModel.mem_of_formula (hM : M.IsInnerModel) {s : ZFSet.{u}}
    (hsM : (s : ZFClass.{u}) ⊆ M) (φ : Language.set.BoundedFormula M 1)
    (hφ : ∀ z : M, φ.Realize id ![z] ↔ z.1 ∈ s) : s ∈ M := by
  obtain ⟨b, hb, hsb⟩ := hM.isAlmostUniversal.exists_superset hsM
  have hsep := hM.satisfiesComprehension.sep_boundedFormula_mem hb φ
  suffices hEq : s = b.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) by
    rwa [hEq]
  ext z
  rw [ZFSet.mem_sep]
  refine ⟨fun hz ↦ ⟨hsb hz, hsM hz, (hφ ⟨z, hsM hz⟩).mpr hz⟩, ?_⟩
  rintro ⟨_, hzM, h⟩
  exact (hφ ⟨z, hzM⟩).mp h

/-- Any set `s ⊆ M` definable in `V` by a $\Delta_0$ formula with parameters in `M` belongs to `M`.
-/
theorem IsInnerModel.mem_of_delta0 (hM : M.IsInnerModel) {s : ZFSet.{u}}
    (hsM : (s : ZFClass.{u}) ⊆ M) (φ : Language.set.BoundedFormula M 1) (hΔ0 : φ.IsDelta0)
    (hφ : ∀ z : ZFSet.{u}, φ.Realize Subtype.val ![z] ↔ z ∈ s) : s ∈ M := by
  refine hM.mem_of_formula hsM φ fun z ↦ ?_
  have habs := hΔ0.realize_subtype_iff hM.isTransitiveClass id ![z]
  rw [Function.comp_id, comp_finOne] at habs
  exact habs.symm.trans (hφ z.1)

/-- Separation on a set `x ∈ M` by a $\Delta_0$ formula with parameters in `M` belongs to `M`. -/
theorem IsInnerModel.sep_of_delta0 (hM : M.IsInnerModel) {x : ZFSet.{u}} (hx : x ∈ M)
    (φ : Language.set.BoundedFormula M 1) (hΔ0 : φ.IsDelta0) :
    x.sep (fun z ↦ φ.Realize Subtype.val ![z]) ∈ M := by
  refine hM.mem_of_delta0 (fun z hz ↦ hM.isTransitiveClass.mem_of_mem hx (ZFSet.mem_sep.mp hz).1)
    ((ZFSet.lastVar 0).bdMem (Term.var (Sum.inl ⟨x, hx⟩)) ⊓ φ)
    ((IsDelta0.mem _ _).inf hΔ0) fun z ↦ ?_
  simp only [realize_inf, Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, Term.realize_var, Sum.elim_inl, ZFSet.mem_sep]
  rfl

/-- Every finite prefix `ZFSet.mkFnPrefix m g` of a sequence `g : ℕ → M` belongs to `M`. -/
theorem IsInnerModel.mkFnPrefix_mem (hM : M.IsInnerModel) {g : ℕ → ZFSet.{u}}
    (hg : ∀ k : ℕ, g k ∈ M) : ∀ m : ℕ, ZFSet.mkFnPrefix m g ∈ M
  | 0 => by
    have h0 : ZFSet.mkFnPrefix 0 g = ∅ := by
      ext p; simp [ZFSet.mem_mkFnPrefix_iff]
    rw [h0]; exact hM.isRudimentaryClosed.empty_mem
  | m + 1 => by
    have hs : ZFSet.mkFnPrefix (m + 1) g =
        insert (ZFSet.pair (ZFSet.zfNat.{u} m) (g m)) (ZFSet.mkFnPrefix m g) := by
      ext p
      simp only [ZFSet.mem_mkFnPrefix_iff, ZFSet.mem_insert_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inr ⟨k, hlt, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨m, Nat.lt_succ_self m, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    rw [hs]
    exact hM.isRudimentaryClosed.insert_mem
      (hM.isRudimentaryClosed.pair_mem (hM.isRudimentaryClosed.natCast_toZFSet_mem m) (hg m))
      (hM.mkFnPrefix_mem hg m)

/-- If a sequence `g : ℕ → M` has finite prefixes uniquely characterized in `V` by a $\Delta_0$
formula `seqF : BoundedFormula M 2`, then the entire `ω`-sequence `ZFSet.mkFnNat g` belongs to `M`.
-/
theorem IsInnerModel.mkFnNat_mem_of_prefix_delta0 (hM : M.IsInnerModel) {g : ℕ → ZFSet.{u}}
    (hg : ∀ k : ℕ, g k ∈ M)
    (seqF : Language.set.BoundedFormula M 2) (hΔ0 : seqF.IsDelta0)
    (hsat : ∀ m : ℕ,
      seqF.Realize Subtype.val ![ZFSet.mkFnPrefix (m + 1) g, ZFSet.zfNat.{u} (m + 1)])
    (huniq : ∀ m : ℕ, ∀ F : ZFSet.{u},
      seqF.Realize Subtype.val ![F, ZFSet.zfNat.{u} (m + 1)] → F = ZFSet.mkFnPrefix (m + 1) g) :
    ZFSet.mkFnNat g ∈ M := by
  have hsM : (ZFSet.mkFnNat g : ZFClass.{u}) ⊆ M := by
    intro p hp
    obtain ⟨k, rfl⟩ := ZFSet.mem_mkFnNat_iff.mp hp
    exact hM.isRudimentaryClosed.pair_mem (hM.isRudimentaryClosed.natCast_toZFSet_mem k) (hg k)
  let wM : M := ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
  let p5 := ZFSet.liftT (ZFSet.liftT (ZFSet.liftT (ZFSet.liftT (ZFSet.lastVar (α := M) 0))))
  let k5 := ZFSet.liftT (ZFSet.liftT (ZFSet.liftT (ZFSet.lastVar (α := M) 1)))
  let y5 := ZFSet.liftT (ZFSet.liftT (ZFSet.lastVar (α := M) 2))
  let F5 := ZFSet.liftT (ZFSet.lastVar (α := M) 3)
  let k'5 := ZFSet.lastVar (α := M) 4
  let body : Language.set.BoundedFormula M 5 :=
    k5.bdMem (Term.var (Sum.inl wM)) ⊓
    ZFSet.isPairF k5 y5 p5 ⊓
    ZFSet.isSuccF k5 k'5 ⊓
    ZFSet.isPairMemF k5 y5 F5 ⊓
    seqF.liftAt 3 0
  have hbodyΔ0 : body.IsDelta0 :=
    ((((IsDelta0.mem _ _).inf (ZFSet.isDelta0_isPairF _ _ _)).inf
      (ZFSet.isDelta0_isSuccF _ _)).inf (ZFSet.isDelta0_isPairMemF _ _ _)).inf
      (hΔ0.liftAt_of_le (Nat.zero_le 2))
  refine hM.mem_of_formula hsM body.ex.ex.ex.ex fun p ↦ ?_
  simp only [realize_ex]
  constructor
  · rintro ⟨k, y, F, k', hbody⟩
    have hV := (hbodyΔ0.realize_subtype_iff hM.isTransitiveClass id
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![p] k) y) F) k')).mpr hbody
    rw [Function.comp_id, comp_snoc, comp_snoc, comp_snoc, comp_snoc, comp_finOne] at hV
    simp only [body, p5, k5, y5, F5, k'5, realize_inf, Term.realize_bdMem, ZFSet.relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, ZFSet.realize_isPairF_zfSet,
      ZFSet.realize_isSuccF_zfSet, ZFSet.realize_isPairMemF_zfSet, ZFSet.realize_liftT,
      ZFSet.realize_lastVar, Term.realize_var, Sum.elim_inl, realize_liftAt_three_zero] at hV
    obtain ⟨⟨⟨⟨hk, hpEq⟩, hk'⟩, hmemF⟩, hPF⟩ := hV
    obtain ⟨m, hkm⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hk
    have hk'_eq : k'.1 = ZFSet.zfNat.{u} (m + 1) := by rw [hk', hkm, ZFSet.zfNat_succ]
    have hFeq : F.1 = ZFSet.mkFnPrefix (m + 1) g := huniq m F.1 (hk'_eq ▸ hPF)
    rw [hFeq, hkm, ZFSet.pair_mem_mkFnPrefix_iff] at hmemF
    have hp0 : p.1 = ZFSet.pair k.1 y.1 := hpEq
    rw [hp0, hkm, hmemF.2]
    exact ZFSet.mem_mkFnNat_iff.mpr ⟨m, rfl⟩
  · intro hp
    obtain ⟨m, hpm⟩ := ZFSet.mem_mkFnNat_iff.mp hp
    refine ⟨⟨ZFSet.zfNat.{u} m, hM.isRudimentaryClosed.natCast_toZFSet_mem m⟩,
      ⟨g m, hg m⟩,
      ⟨ZFSet.mkFnPrefix (m + 1) g, hM.mkFnPrefix_mem hg (m + 1)⟩,
      ⟨ZFSet.zfNat.{u} (m + 1), hM.isRudimentaryClosed.natCast_toZFSet_mem (m + 1)⟩, ?_⟩
    refine (hbodyΔ0.realize_subtype_iff hM.isTransitiveClass id _).mp ?_
    rw [Function.comp_id, comp_snoc, comp_snoc, comp_snoc, comp_snoc, comp_finOne]
    simp only [body, p5, k5, y5, F5, k'5, realize_inf, Term.realize_bdMem, ZFSet.relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, ZFSet.realize_isPairF_zfSet,
      ZFSet.realize_isSuccF_zfSet, ZFSet.realize_isPairMemF_zfSet, ZFSet.realize_liftT,
      ZFSet.realize_lastVar, Term.realize_var, Sum.elim_inl, realize_liftAt_three_zero]
    exact ⟨⟨⟨⟨ZFSet.zfNat_mem_omega m, hpm⟩, ZFSet.zfNat_succ m⟩,
      ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨Nat.lt_succ_self m, rfl⟩⟩, hsat m⟩

/-- If `ZFSet.mkFnNat g ∈ M`, then `ZFSet.iUnion g ∈ M`. -/
theorem IsInnerModel.iUnion_mem_of_mkFnNat (hM : M.IsInnerModel) {g : ℕ → ZFSet.{u}}
    (hf : ZFSet.mkFnNat g ∈ M) : ZFSet.iUnion g ∈ M := by
  have hsM : (ZFSet.iUnion g : ZFClass.{u}) ⊆ M := by
    intro z hz
    obtain ⟨k, hzk⟩ := ZFSet.mem_iUnion.mp hz
    have hpM : ZFSet.pair (ZFSet.zfNat.{u} k) (g k) ∈ M :=
      hM.isTransitiveClass.mem_of_mem hf (ZFSet.mem_mkFnNat_iff.mpr ⟨k, rfl⟩)
    obtain ⟨u, hu, hgu⟩ := ZFSet.exists_mem_pair_mem_right (ZFSet.zfNat.{u} k) (g k)
    have hgkM : g k ∈ M :=
      hM.isTransitiveClass.mem_of_mem (hM.isTransitiveClass.mem_of_mem hpM hu) hgu
    exact hM.isTransitiveClass.mem_of_mem hgkM hzk
  let fM : M := ⟨ZFSet.mkFnNat g, hf⟩
  let φ : Language.set.BoundedFormula M 1 :=
    bdEx (Term.var (Sum.inl fM))
      (ZFSet.bdExPair (ZFSet.lastVar 1)
        ((ZFSet.liftT (ZFSet.liftT (ZFSet.liftT (ZFSet.lastVar 0)))).bdMem (ZFSet.lastVar 3)))
  refine hM.mem_of_delta0 hsM φ
    (IsDelta0.bdEx _ (ZFSet.isDelta0_bdExPair _ (IsDelta0.mem _ _))) fun z ↦ ?_
  simp only [φ, realize_bdEx, ZFSet.realize_bdExPair_zfSet, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, ZFSet.realize_lastVar,
    ZFSet.realize_liftT, Term.realize_var, Sum.elim_inl, ZFSet.mem_iUnion]
  constructor
  · rintro ⟨p, hp, k, y, rfl, hzy⟩
    obtain ⟨m, hm⟩ := ZFSet.mem_mkFnNat_iff.mp hp
    obtain ⟨_, rfl⟩ := ZFSet.pair_inj.mp hm
    exact ⟨m, hzy⟩
  · rintro ⟨m, hzm⟩
    exact ⟨ZFSet.pair (ZFSet.zfNat.{u} m) (g m), ZFSet.mem_mkFnNat_iff.mpr ⟨m, rfl⟩,
      ZFSet.zfNat.{u} m, g m, rfl, hzm⟩

end ZFClass

/-! ### Additional $\Delta_0$ combinators -/

namespace ZFSet

section ExtraCombinators

variable {α : Type*}

/-- Lift a term by 2 bound variables. -/
abbrev liftT2 {n : ℕ} (t : Language.set.Term (α ⊕ Fin n)) : Language.set.Term (α ⊕ Fin (n + 2)) :=
  liftT (liftT t)

/-- Lift a term by 3 bound variables. -/
abbrev liftT3 {n : ℕ} (t : Language.set.Term (α ⊕ Fin n)) : Language.set.Term (α ⊕ Fin (n + 3)) :=
  liftT (liftT (liftT t))

/-- Lift a term by 4 bound variables. -/
abbrev liftT4 {n : ℕ} (t : Language.set.Term (α ⊕ Fin n)) : Language.set.Term (α ⊕ Fin (n + 4)) :=
  liftT (liftT (liftT (liftT t)))

private lemma realize_liftAt_one_last' {n : ℕ} (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a b : ZFSet.{u}) :
    (ψ.liftAt 1 n).Realize v (Fin.snoc (Fin.snoc xs a) b) ↔ ψ.Realize v (Fin.snoc xs b) := by
  have h := BoundedFormula.realize_liftAt (L := Language.set) (M := ZFSet.{u}) (n := n + 1)
    (n' := 1) (m := n) (Nat.le_succ n) (φ := ψ) (v := v) (xs := Fin.snoc (Fin.snoc xs a) b)
  rw [h]
  refine iff_of_eq (congrArg (BoundedFormula.Realize ψ v) ?_)
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc]
  · simp [Fin.snoc, j.is_lt]

/-- $\Delta_0$ formula characterizing `x = zfNat k` for a concrete `k : ℕ`. -/
def isNatConstF : (k : ℕ) → {n : ℕ} → Language.set.Term (α ⊕ Fin n) →
    Language.set.BoundedFormula α n
  | 0, _, x => isEmptyF x
  | k + 1, n, x => bdEx x (isNatConstF k (lastVar n) ⊓ isSuccF (lastVar n) (liftT x))

lemma isDelta0_isNatConstF : ∀ (k : ℕ) {n : ℕ} (x : Language.set.Term (α ⊕ Fin n)),
    (isNatConstF k x).IsDelta0
  | 0, _, x => isDelta0_isEmptyF x
  | k + 1, _, _ =>
    IsDelta0.bdEx _ ((isDelta0_isNatConstF k _).inf (isDelta0_isSuccF _ _))

@[simp] lemma realize_isNatConstF_zfSet :
    ∀ (k : ℕ) {n : ℕ} (x : Language.set.Term (α ⊕ Fin n))
      (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      (isNatConstF k x).Realize v xs ↔ x.realize (Sum.elim v xs) = zfNat.{u} k
  | 0, _, x, v, xs => by
    simp only [isNatConstF, realize_isEmptyF_zfSet, zfNat_zero]
  | k + 1, _, x, v, xs => by
    simp only [isNatConstF, realize_bdEx, realize_inf, realize_isNatConstF_zfSet k,
      realize_isSuccF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      realize_lastVar, realize_liftT]
    constructor
    · rintro ⟨y, _, rfl, hx⟩
      rw [hx, zfNat_succ]
    · intro hx
      refine ⟨zfNat.{u} k, ?_, rfl, hx.trans (zfNat_succ k)⟩
      rw [hx, zfNat_succ]
      exact mem_insert_iff.mpr (Or.inl rfl)

/-- Double bounded-`sUnion` existential: `∃ p ∈ ⋃₀ z, ∃ y ∈ ⋃₀ p, ψ(y)`. -/
def bdExSUnion2 {n : ℕ} (z : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) : Language.set.BoundedFormula α n :=
  bdExSUnion z (bdExSUnion (lastVar n) (ψ.liftAt 1 n))

lemma isDelta0_bdExSUnion2 {n : ℕ} (z : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 1)} (hψ : ψ.IsDelta0) :
    (bdExSUnion2 z ψ).IsDelta0 :=
  isDelta0_bdExSUnion _ (isDelta0_bdExSUnion _ (hψ.liftAt_of_le (Nat.le_succ n)))

lemma realize_bdExSUnion2_zfSet {n : ℕ} (z : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (bdExSUnion2 z ψ).Realize v xs ↔
      ∃ p ∈ ⋃₀ (z.realize (Sum.elim v xs)), ∃ y ∈ ⋃₀ p, ψ.Realize v (Fin.snoc xs y) := by
  simp only [bdExSUnion2, realize_bdExSUnion_zfSet, realize_liftAt_one_last', realize_lastVar]

/-- Triple bounded-`sUnion` existential: `∃ p1 ∈ ⋃₀ z, ∃ p2 ∈ ⋃₀ p1, ∃ y ∈ ⋃₀ p2, ψ(y)`. -/
def bdExSUnion3 {n : ℕ} (z : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) : Language.set.BoundedFormula α n :=
  bdExSUnion z (bdExSUnion2 (lastVar n) (ψ.liftAt 1 n))

lemma isDelta0_bdExSUnion3 {n : ℕ} (z : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 1)} (hψ : ψ.IsDelta0) :
    (bdExSUnion3 z ψ).IsDelta0 :=
  isDelta0_bdExSUnion _ (isDelta0_bdExSUnion2 _ (hψ.liftAt_of_le (Nat.le_succ n)))

lemma realize_bdExSUnion3_zfSet {n : ℕ} (z : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (bdExSUnion3 z ψ).Realize v xs ↔
      ∃ p1 ∈ ⋃₀ (z.realize (Sum.elim v xs)), ∃ p2 ∈ ⋃₀ p1, ∃ y ∈ ⋃₀ p2,
        ψ.Realize v (Fin.snoc xs y) := by
  simp only [bdExSUnion3, realize_bdExSUnion_zfSet, realize_bdExSUnion2_zfSet,
    realize_liftAt_one_last', realize_lastVar]

/-- `q = quad t m a b` (right-nested Kuratowski quadruple `pair t (pair m (pair a b))`). -/
def isCodeQuadF {n : ℕ} (t m a b q : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair q
    ((liftT (lastVar n)).bdEqual (liftT2 t) ⊓
      bdExPair (lastVar (n + 1))
        ((liftT (lastVar (n + 2))).bdEqual (liftT4 m) ⊓
          isPairF (liftT4 a) (liftT4 b) (lastVar (n + 3))))

lemma isDelta0_isCodeQuadF {n : ℕ} (t m a b q : Language.set.Term (α ⊕ Fin n)) :
    (isCodeQuadF t m a b q).IsDelta0 :=
  isDelta0_bdExPair _ ((IsDelta0.equal _ _).inf
    (isDelta0_bdExPair _ ((IsDelta0.equal _ _).inf (isDelta0_isPairF _ _ _))))

@[simp] lemma realize_isCodeQuadF_zfSet {n : ℕ} (t m a b q : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isCodeQuadF t m a b q).Realize v xs ↔
      q.realize (Sum.elim v xs) =
        quad (t.realize (Sum.elim v xs)) (m.realize (Sum.elim v xs))
          (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) := by
  simp only [isCodeQuadF, realize_bdExPair_zfSet, realize_inf, realize_bdEqual,
    realize_isPairF_zfSet, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨t', r1, hq, rfl, m', r2, rfl, rfl, rfl⟩; exact hq
  · intro hq; exact ⟨_, pair _ (pair _ _), hq, rfl, _, pair _ _, rfl, rfl, rfl⟩

/-- Bounded existential destructuring a code quadruple: `∃ t m a b, q = quad t m a b ∧ ψ`. -/
def bdExQuad {n : ℕ} (q : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 4)) : Language.set.BoundedFormula α n :=
  bdExSUnion q
    (bdExSUnion2 (liftT q)
      (bdExSUnion3 (liftT2 q)
        (bdExSUnion3 (liftT3 q)
          (isCodeQuadF (liftT3 (lastVar n)) (liftT2 (lastVar (n + 1)))
            (liftT (lastVar (n + 2))) (lastVar (n + 3)) (liftT4 q) ⊓ ψ))))

lemma isDelta0_bdExQuad {n : ℕ} (q : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 4)} (hψ : ψ.IsDelta0) :
    (bdExQuad q ψ).IsDelta0 :=
  isDelta0_bdExSUnion _ (isDelta0_bdExSUnion2 _ (isDelta0_bdExSUnion3 _
    (isDelta0_bdExSUnion3 _ ((isDelta0_isCodeQuadF _ _ _ _ _).inf hψ))))

lemma realize_bdExQuad_zfSet {n : ℕ} (q : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 4))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (bdExQuad q ψ).Realize v xs ↔
      ∃ t m a b : ZFSet.{u}, q.realize (Sum.elim v xs) = quad t m a b ∧
        ψ.Realize v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs t) m) a) b) := by
  simp only [bdExQuad, realize_bdExSUnion_zfSet, realize_bdExSUnion2_zfSet,
    realize_bdExSUnion3_zfSet, realize_inf, realize_isCodeQuadF_zfSet,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨t, _, _, _, m, _, _, _, _, _, a, _, _, _, _, _, b, _, hq, hψ⟩
    exact ⟨t, m, a, b, hq, hψ⟩
  · rintro ⟨t, m, a, b, hq, hψ⟩
    have hq' : q.realize (Sum.elim v xs) = pair t (pair m (pair a b)) := hq
    refine ⟨t, hq' ▸ mem_sUnion_pair_left t (pair m (pair a b)),
      pair m (pair a b), hq' ▸ mem_sUnion_pair_right t (pair m (pair a b)),
      m, mem_sUnion_pair_left m (pair a b),
      pair m (pair a b), hq' ▸ mem_sUnion_pair_right t (pair m (pair a b)),
      pair a b, mem_sUnion_pair_right m (pair a b),
      a, mem_sUnion_pair_left a b,
      pair m (pair a b), hq' ▸ mem_sUnion_pair_right t (pair m (pair a b)),
      pair a b, mem_sUnion_pair_right m (pair a b),
      b, mem_sUnion_pair_right a b, hq, hψ⟩

/-- `∃ tag a1 a2, c = quad tag m a1 a2`. -/
def hasArityF {n : ℕ} (c m : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExQuad c ((liftT2 (lastVar (n + 1))).bdEqual (liftT4 m))

lemma isDelta0_hasArityF {n : ℕ} (c m : Language.set.Term (α ⊕ Fin n)) :
    (hasArityF c m).IsDelta0 :=
  isDelta0_bdExQuad _ (IsDelta0.equal _ _)

@[simp] lemma realize_hasArityF_zfSet {n : ℕ} (c m : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (hasArityF c m).Realize v xs ↔
      ∃ tag a1 a2 : ZFSet.{u},
        c.realize (Sum.elim v xs) = quad tag (m.realize (Sum.elim v xs)) a1 a2 := by
  simp only [hasArityF, realize_bdExQuad_zfSet, realize_bdEqual, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨tag, m', a1, a2, hc, rfl⟩; exact ⟨tag, a1, a2, hc⟩
  · rintro ⟨tag, a1, a2, hc⟩; exact ⟨tag, _, a1, a2, hc, rfl⟩

/-- `c ∈ pairDom D`. -/
def isPairDomMemF {n : ℕ} (c D : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx D (bdExSUnion (lastVar n) (isPairF (liftT2 c) (lastVar (n + 1)) (liftT (lastVar n))))

lemma isDelta0_isPairDomMemF {n : ℕ} (c D : Language.set.Term (α ⊕ Fin n)) :
    (isPairDomMemF c D).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_bdExSUnion _ (isDelta0_isPairF _ _ _))

@[simp] lemma realize_isPairDomMemF_zfSet {n : ℕ} (c D : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isPairDomMemF c D).Realize v xs ↔
      c.realize (Sum.elim v xs) ∈ pairDom (D.realize (Sum.elim v xs)) := by
  simp only [isPairDomMemF, realize_bdEx, realize_bdExSUnion_zfSet, realize_isPairF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar,
    realize_liftT, mem_pairDom_iff]
  constructor
  · rintro ⟨p, hp, R, _, rfl⟩; exact ⟨R, hp⟩
  · rintro ⟨R, hR⟩; exact ⟨pair _ R, hR, R, mem_sUnion_pair_right _ R, rfl⟩

/-- `u = {∅}`. -/
def isEmptyTupleSetF {n : ℕ} (u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll u (isEmptyF (lastVar n)) ⊓ bdEx u (isEmptyF (lastVar n))

lemma isDelta0_isEmptyTupleSetF {n : ℕ} (u : Language.set.Term (α ⊕ Fin n)) :
    (isEmptyTupleSetF u).IsDelta0 :=
  (IsDelta0.bdAll _ (isDelta0_isEmptyF _)).inf (IsDelta0.bdEx _ (isDelta0_isEmptyF _))

@[simp] lemma realize_isEmptyTupleSetF_zfSet {n : ℕ} (u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isEmptyTupleSetF u).Realize v xs ↔ u.realize (Sum.elim v xs) = {∅} := by
  simp only [isEmptyTupleSetF, realize_inf, realize_bdAll, realize_bdEx, realize_isEmptyF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar]
  constructor
  · rintro ⟨hall, x, hx, rfl⟩
    ext y; rw [mem_singleton]
    exact ⟨hall y, fun hy ↦ hy ▸ hx⟩
  · intro hu
    rw [hu]
    exact ⟨fun y hy ↦ mem_singleton.mp hy, ∅, mem_singleton.mpr rfl, rfl⟩

/-- `{pair ∅ z} ∈ R`. -/
def isSingletonPairEmptyMemF {n : ℕ} (z R : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx R
    (bdEx (lastVar n)
      (isSingletonF (lastVar (n + 1)) (liftT (lastVar n)) ⊓
        bdExPair (lastVar (n + 1))
          (isEmptyF (liftT (lastVar (n + 2))) ⊓
            (lastVar (n + 3)).bdEqual (liftT4 z))))

lemma isDelta0_isSingletonPairEmptyMemF {n : ℕ} (z R : Language.set.Term (α ⊕ Fin n)) :
    (isSingletonPairEmptyMemF z R).IsDelta0 :=
  IsDelta0.bdEx _ (IsDelta0.bdEx _ ((isDelta0_isSingletonF _ _).inf
    (isDelta0_bdExPair _ ((isDelta0_isEmptyF _).inf (IsDelta0.equal _ _)))))

@[simp] lemma realize_isSingletonPairEmptyMemF_zfSet {n : ℕ}
    (z R : Language.set.Term (α ⊕ Fin n)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isSingletonPairEmptyMemF z R).Realize v xs ↔
      {pair ∅ (z.realize (Sum.elim v xs))} ∈ R.realize (Sum.elim v xs) := by
  simp only [isSingletonPairEmptyMemF, realize_bdEx, realize_inf, realize_isSingletonF_zfSet,
    realize_bdExPair_zfSet, realize_isEmptyF_zfSet, realize_bdEqual, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨s, hs, p, _, rfl, e, y, rfl, rfl, rfl⟩; exact hs
  · intro h
    exact ⟨{pair ∅ _}, h, pair ∅ _, mem_singleton.mpr rfl, rfl, ∅, _, rfl, rfl, rfl⟩

/-- `∃ R, pair (quad tag m a1 a2) R ∈ D`. -/
def hasQuadInF {n : ℕ} (D : Language.set.Term (α ⊕ Fin n)) (tag : ℕ)
    (m a1 a2 : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  bdEx D
    (bdExPair (lastVar n)
      (bdExQuad (liftT (lastVar (n + 1)))
        (isNatConstF tag (liftT3 (lastVar (n + 3))) ⊓
          (liftT2 (lastVar (n + 4))).bdEqual (liftT3 (liftT4 m)) ⊓
          (liftT (lastVar (n + 5))).bdEqual (liftT3 (liftT4 a1)) ⊓
          (lastVar (n + 6)).bdEqual (liftT3 (liftT4 a2)))))

lemma isDelta0_hasQuadInF {n : ℕ} (D : Language.set.Term (α ⊕ Fin n)) (tag : ℕ)
    (m a1 a2 : Language.set.Term (α ⊕ Fin n)) :
    (hasQuadInF D tag m a1 a2).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_bdExPair _ (isDelta0_bdExQuad _
    ((((isDelta0_isNatConstF tag _).inf (IsDelta0.equal _ _)).inf (IsDelta0.equal _ _)).inf
      (IsDelta0.equal _ _))))

lemma realize_hasQuadInF_zfSet {n : ℕ} (D : Language.set.Term (α ⊕ Fin n)) (tag : ℕ)
    (m a1 a2 : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (hasQuadInF D tag m a1 a2).Realize v xs ↔
      ∃ R : ZFSet.{u},
        pair (quad (zfNat.{u} tag) (m.realize (Sum.elim v xs))
          (a1.realize (Sum.elim v xs)) (a2.realize (Sum.elim v xs))) R ∈
            D.realize (Sum.elim v xs) := by
  simp only [hasQuadInF, realize_bdEx, realize_bdExPair_zfSet, realize_bdExQuad_zfSet,
    realize_inf, realize_isNatConstF_zfSet, realize_bdEqual, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨p, hp, c, R, rfl, t', m', a1', a2', rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    exact ⟨R, hp⟩
  · rintro ⟨R, hR⟩
    exact ⟨pair _ R, hR, _, R, rfl, zfNat tag, _, _, _, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩

/-- `∃ R, pair (quad tag m a1 ∅) R ∈ D`. -/
def hasQuadEmptyInF {n : ℕ} (D : Language.set.Term (α ⊕ Fin n)) (tag : ℕ)
    (m a1 : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  bdEx D
    (bdExPair (lastVar n)
      (bdExQuad (liftT (lastVar (n + 1)))
        (isNatConstF tag (liftT3 (lastVar (n + 3))) ⊓
          (liftT2 (lastVar (n + 4))).bdEqual (liftT3 (liftT4 m)) ⊓
          (liftT (lastVar (n + 5))).bdEqual (liftT3 (liftT4 a1)) ⊓
          isEmptyF (lastVar (n + 6)))))

lemma isDelta0_hasQuadEmptyInF {n : ℕ} (D : Language.set.Term (α ⊕ Fin n)) (tag : ℕ)
    (m a1 : Language.set.Term (α ⊕ Fin n)) :
    (hasQuadEmptyInF D tag m a1).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_bdExPair _ (isDelta0_bdExQuad _
    ((((isDelta0_isNatConstF tag _).inf (IsDelta0.equal _ _)).inf (IsDelta0.equal _ _)).inf
      (isDelta0_isEmptyF _))))

lemma realize_hasQuadEmptyInF_zfSet {n : ℕ} (D : Language.set.Term (α ⊕ Fin n)) (tag : ℕ)
    (m a1 : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (hasQuadEmptyInF D tag m a1).Realize v xs ↔
      ∃ R : ZFSet.{u},
        pair (quad (zfNat.{u} tag) (m.realize (Sum.elim v xs))
          (a1.realize (Sum.elim v xs)) ∅) R ∈ D.realize (Sum.elim v xs) := by
  simp only [hasQuadEmptyInF, realize_bdEx, realize_bdExPair_zfSet, realize_bdExQuad_zfSet,
    realize_inf, realize_isNatConstF_zfSet, realize_bdEqual, realize_isEmptyF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar,
    realize_liftT]
  constructor
  · rintro ⟨p, hp, c, R, rfl, t', m', a1', a2', rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    exact ⟨R, hp⟩
  · rintro ⟨R, hR⟩
    exact ⟨pair _ R, hR, _, R, rfl, zfNat tag, _, _, ∅, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩

/-- `∃ R, pair (quad 0 m ∅ ∅) R ∈ D`. -/
def hasQuadZeroInF {n : ℕ} (D m : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx D
    (bdExPair (lastVar n)
      (bdExQuad (liftT (lastVar (n + 1)))
        (isNatConstF 0 (liftT3 (lastVar (n + 3))) ⊓
          (liftT2 (lastVar (n + 4))).bdEqual (liftT3 (liftT4 m)) ⊓
          isEmptyF (liftT (lastVar (n + 5))) ⊓
          isEmptyF (lastVar (n + 6)))))

lemma isDelta0_hasQuadZeroInF {n : ℕ} (D m : Language.set.Term (α ⊕ Fin n)) :
    (hasQuadZeroInF D m).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_bdExPair _ (isDelta0_bdExQuad _
    ((((isDelta0_isNatConstF 0 _).inf (IsDelta0.equal _ _)).inf (isDelta0_isEmptyF _)).inf
      (isDelta0_isEmptyF _))))

lemma realize_hasQuadZeroInF_zfSet {n : ℕ} (D m : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (hasQuadZeroInF D m).Realize v xs ↔
      ∃ R : ZFSet.{u},
        pair (quad (zfNat.{u} 0) (m.realize (Sum.elim v xs)) ∅ ∅) R ∈
          D.realize (Sum.elim v xs) := by
  simp only [hasQuadZeroInF, realize_bdEx, realize_bdExPair_zfSet, realize_bdExQuad_zfSet,
    realize_inf, realize_isNatConstF_zfSet, realize_bdEqual, realize_isEmptyF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar,
    realize_liftT]
  constructor
  · rintro ⟨p, hp, c, R, rfl, t', m', a1', a2', rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    exact ⟨R, hp⟩
  · rintro ⟨R, hR⟩
    exact ⟨pair _ R, hR, _, R, rfl, zfNat 0, _, ∅, ∅, rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩

/-! ### $\Delta_0$ formulas and inner-model membership for `powSeq t`, `termsSet t`, `IsTerm`,
`TermEval` -/

/-- `s' = { insert (pair k y) u | u ∈ s, y ∈ t }`. -/
def isPowStepF {n : ℕ} (t k s s' : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll s'
    (bdEx (liftT s)
      (bdEx (liftT2 t)
        (isInsertPairF (liftT3 k) (lastVar (n + 2))
          (liftT (lastVar (n + 1))) (liftT2 (lastVar n))))) ⊓
  bdAll s
    (bdAll (liftT t)
      (isInsertPairMemF (liftT2 k) (lastVar (n + 1))
        (liftT (lastVar n)) (liftT2 s')))

lemma isDelta0_isPowStepF {n : ℕ} (t k s s' : Language.set.Term (α ⊕ Fin n)) :
    (isPowStepF t k s s').IsDelta0 :=
  (IsDelta0.bdAll _ (IsDelta0.bdEx _ (IsDelta0.bdEx _ (isDelta0_isInsertPairF _ _ _ _)))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ (isDelta0_isInsertPairMemF _ _ _ _)))

lemma realize_isPowStepF_zfSet {n : ℕ} (t k s s' : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isPowStepF t k s s').Realize v xs ↔
      ∀ w : ZFSet.{u}, w ∈ s'.realize (Sum.elim v xs) ↔
        ∃ u ∈ s.realize (Sum.elim v xs), ∃ y ∈ t.realize (Sum.elim v xs),
          w = insert (pair (k.realize (Sum.elim v xs)) y) u := by
  simp only [isPowStepF, realize_inf, realize_bdAll, realize_bdEx, realize_isInsertPairF_zfSet,
    realize_isInsertPairMemF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨h1, h2⟩ w
    exact ⟨h1 w, fun ⟨u, hu, y, hy, hw⟩ ↦ hw ▸ h2 u hu y hy⟩
  · intro h
    exact ⟨fun w hw ↦ (h w).mp hw, fun u hu y hy ↦ (h _).mpr ⟨u, hu, y, hy, rfl⟩⟩

/-- $\Delta_0$ recurrence formula characterizing `powSeq t` on domain `d`. -/
def isPowSeqF {n : ℕ} (P t d : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isFnF P d ⊓
  bdAll d
    ((isEmptyF (lastVar n)).imp
      (bdAllApp (liftT P) (lastVar n) (isEmptyTupleSetF (lastVar (n + 1))))) ⊓
  bdAll d
    (bdAll (liftT d)
      ((isSuccF (liftT (lastVar n)) (lastVar (n + 1))).imp
        (bdAllApp (liftT2 P) (liftT (lastVar n))
          (bdAllApp (liftT3 P) (liftT (lastVar (n + 1)))
            (isPowStepF (liftT4 t) (liftT3 (lastVar n))
              (liftT (lastVar (n + 2))) (lastVar (n + 3)))))))

lemma isDelta0_isPowSeqF {n : ℕ} (P t d : Language.set.Term (α ⊕ Fin n)) :
    (isPowSeqF P t d).IsDelta0 :=
  ((isDelta0_isFnF _ _).inf
    (IsDelta0.bdAll _ ((isDelta0_isEmptyF _).imp
      (isDelta0_bdAllApp _ _ (isDelta0_isEmptyTupleSetF _))))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ ((isDelta0_isSuccF _ _).imp
      (isDelta0_bdAllApp _ _ (isDelta0_bdAllApp _ _ (isDelta0_isPowStepF _ _ _ _))))))

/-- Semantic characterization of `isPowSeqF`. -/
def IsPowSeq (P t d : ZFSet.{u}) : Prop :=
  IsFn P d ∧
  (∀ k ∈ d, k = ∅ → ∀ s, pair k s ∈ P → s = {∅}) ∧
  (∀ k ∈ d, ∀ k' ∈ d, k' = insert k k →
    ∀ s, pair k s ∈ P → ∀ s', pair k' s' ∈ P →
      ∀ w, w ∈ s' ↔ ∃ u ∈ s, ∃ y ∈ t, w = insert (pair k y) u)

lemma realize_isPowSeqF_zfSet {n : ℕ} (P t d : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isPowSeqF P t d).Realize v xs ↔
      IsPowSeq (P.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs))
        (d.realize (Sum.elim v xs)) := by
  simp only [isPowSeqF, IsPowSeq, realize_inf, realize_isFnF_zfSet, realize_bdAll, realize_imp,
    realize_isEmptyF_zfSet, realize_bdAllApp_zfSet, realize_isEmptyTupleSetF_zfSet,
    realize_isSuccF_zfSet, realize_isPowStepF_zfSet, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT, and_assoc]

lemma isPowSeq_mkFnPrefix (t : ZFSet.{u}) (m : ℕ) :
    IsPowSeq (mkFnPrefix (m + 1) (tuplePower t)) t (zfNat.{u} (m + 1)) := by
  refine ⟨isFn_mkFnPrefix _ _, ?_, ?_⟩
  · intro k hk hk0 s hs
    obtain ⟨j, _, rfl⟩ := mem_zfNat_iff.mp hk
    obtain rfl : j = 0 := zfNat_injective (hk0.trans (zfNat_zero).symm)
    rw [(pair_mem_mkFnPrefix_iff.mp hs).2]; rfl
  · intro k hk k' hk' hsucc s hs s' hs' w
    obtain ⟨j, _, rfl⟩ := mem_zfNat_iff.mp hk
    obtain ⟨j', _, rfl⟩ := mem_zfNat_iff.mp hk'
    have hj' : j' = j + 1 := zfNat_injective (hsucc.trans (zfNat_succ j).symm)
    subst hj'
    rw [(pair_mem_mkFnPrefix_iff.mp hs).2, (pair_mem_mkFnPrefix_iff.mp hs').2]
    exact mem_tuplePower_succ

lemma isPowSeq_prefix_unique {P t : ZFSet.{u}} {m : ℕ}
    (hP : IsPowSeq P t (zfNat.{u} (m + 1))) :
    P = mkFnPrefix (m + 1) (tuplePower t) := by
  have hval : ∀ k : ℕ, k < m + 1 → pair (zfNat.{u} k) (tuplePower t k) ∈ P := by
    intro k
    induction k with
    | zero =>
      intro h0
      obtain ⟨s, hs⟩ := hP.1.2.1 (zfNat 0) (zfNat_mem_zfNat_iff.mpr h0)
      have hs0 := hP.2.1 (zfNat 0) (zfNat_mem_zfNat_iff.mpr h0) zfNat_zero s hs
      change pair (zfNat 0) {∅} ∈ P; rw [← hs0]; exact hs
    | succ k ih =>
      intro hk1
      have hk : k < m + 1 := Nat.lt_of_succ_lt hk1
      have hsk := ih hk
      obtain ⟨s', hs'⟩ := hP.1.2.1 (zfNat (k + 1)) (zfNat_mem_zfNat_iff.mpr hk1)
      have hEq : s' = tuplePower t (k + 1) := by
        ext w
        rw [hP.2.2 (zfNat k) (zfNat_mem_zfNat_iff.mpr hk)
          (zfNat (k + 1)) (zfNat_mem_zfNat_iff.mpr hk1) (zfNat_succ k) _ hsk s' hs' w]
        exact mem_tuplePower_succ.symm
      rwa [← hEq]
  refine hP.1.ext (isFn_mkFnPrefix _ _) fun x hx y ↦ ?_
  obtain ⟨k, hk, rfl⟩ := mem_zfNat_iff.mp hx
  rw [pair_mem_mkFnPrefix_iff]
  exact ⟨fun hy ↦ ⟨hk, hP.1.unique hx hy (hval k hk)⟩, fun ⟨_, hy⟩ ↦ hy ▸ hval k hk⟩

lemma isPowSeq_omega_iff {P t : ZFSet.{u}} :
    IsPowSeq P t ZFSet.omega ↔ P = powSeq t := by
  constructor
  · intro hP
    have hval : ∀ k : ℕ, pair (zfNat.{u} k) (tuplePower t k) ∈ P := by
      intro k
      induction k with
      | zero =>
        obtain ⟨s, hs⟩ := hP.1.2.1 (zfNat 0) (zfNat_mem_omega 0)
        have hs0 := hP.2.1 (zfNat 0) (zfNat_mem_omega 0) zfNat_zero s hs
        change pair (zfNat 0) {∅} ∈ P; rw [← hs0]; exact hs
      | succ k ih =>
        obtain ⟨s', hs'⟩ := hP.1.2.1 (zfNat (k + 1)) (zfNat_mem_omega (k + 1))
        have hEq : s' = tuplePower t (k + 1) := by
          ext w
          rw [hP.2.2 (zfNat k) (zfNat_mem_omega k)
            (zfNat (k + 1)) (zfNat_mem_omega (k + 1)) (zfNat_succ k) _ ih s' hs' w]
          exact mem_tuplePower_succ.symm
        rwa [← hEq]
    refine hP.1.ext (isFn_powSeq t) fun x hx y ↦ ?_
    obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hx
    rw [pair_mem_powSeq_iff]
    exact ⟨fun hy ↦ hP.1.unique hx hy (hval k), fun hy ↦ hy ▸ hval k⟩
  · rintro rfl
    refine ⟨isFn_powSeq t, ?_, ?_⟩
    · intro k hk hk0 s hs
      obtain ⟨j, rfl⟩ := mem_omega_iff_exists_zfNat.mp hk
      obtain rfl : j = 0 := zfNat_injective (hk0.trans zfNat_zero.symm)
      rw [pair_mem_powSeq_iff.mp hs]; rfl
    · intro k hk k' hk' hsucc s hs s' hs' w
      obtain ⟨j, rfl⟩ := mem_omega_iff_exists_zfNat.mp hk
      obtain ⟨j', rfl⟩ := mem_omega_iff_exists_zfNat.mp hk'
      obtain rfl : j' = j + 1 := zfNat_injective (hsucc.trans (zfNat_succ j).symm)
      rw [pair_mem_powSeq_iff.mp hs, pair_mem_powSeq_iff.mp hs']
      exact mem_tuplePower_succ

/-- Every finite tuple space `tuplePower t k` belongs to any inner model containing `t`. -/
lemma tuplePower_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {t : ZFSet.{u}} (ht : t ∈ M) : ∀ k : ℕ, tuplePower t k ∈ M
  | 0 => hM.isRudimentaryClosed.singleton_mem hM.isRudimentaryClosed.empty_mem
  | k + 1 => by
    have hkM := tuplePower_mem_of_isInnerModel hM ht k
    have hsM : (tuplePower t (k + 1) : ZFClass.{u}) ⊆ M := by
      intro s hs
      obtain ⟨u, hu, y, hy, rfl⟩ := mem_tuplePower_succ.mp hs
      exact hM.isRudimentaryClosed.insert_mem
        (hM.isRudimentaryClosed.pair_mem (hM.isRudimentaryClosed.natCast_toZFSet_mem k)
          (hM.isTransitiveClass.mem_of_mem ht hy))
        (hM.isTransitiveClass.mem_of_mem hkM hu)
    let kM : M := ⟨zfNat.{u} k, hM.isRudimentaryClosed.natCast_toZFSet_mem k⟩
    let sM : M := ⟨tuplePower t k, hkM⟩
    let tM : M := ⟨t, ht⟩
    let φ : Language.set.BoundedFormula M 1 :=
      bdEx (Term.var (Sum.inl sM))
        (bdEx (Term.var (Sum.inl tM))
          (isInsertPairF (Term.var (Sum.inl kM)) (lastVar 2) (liftT (lastVar 1))
            (liftT2 (lastVar 0))))
    refine ZFClass.IsInnerModel.mem_of_delta0 hM hsM φ
      (IsDelta0.bdEx _ (IsDelta0.bdEx _ (isDelta0_isInsertPairF _ _ _ _))) fun s ↦ ?_
    simp only [φ, realize_bdEx, realize_isInsertPairF_zfSet, ZFSet.relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT,
      Term.realize_var, Sum.elim_inl, mem_tuplePower_succ, kM, sM, tM]
    rfl

/-- The tuple-power sequence `powSeq t` belongs to any inner model containing `t`. -/
lemma powSeq_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {t : ZFSet.{u}} (ht : t ∈ M) : powSeq t ∈ M := by
  let tM : M := ⟨t, ht⟩
  let seqF : Language.set.BoundedFormula M 2 :=
    isPowSeqF (liftT (lastVar 0)) (Term.var (Sum.inl tM)) (lastVar 1)
  refine ZFClass.IsInnerModel.mkFnNat_mem_of_prefix_delta0 hM
    (tuplePower_mem_of_isInnerModel hM ht) seqF (isDelta0_isPowSeqF _ _ _) ?_ ?_
  · intro m
    rw [realize_isPowSeqF_zfSet]
    exact isPowSeq_mkFnPrefix t m
  · intro m F hF
    rw [realize_isPowSeqF_zfSet] at hF
    exact isPowSeq_prefix_unique hF

/-- `u ∈ termsSet t` (with `w = ZFSet.omega`). -/
def isTermsSetMemF {n : ℕ} (t w u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair u
    ((isNatConstF 0 (liftT (lastVar n)) ⊓ (lastVar (n + 1)).bdMem (liftT2 w)) ⊔
     (isNatConstF 1 (liftT (lastVar n)) ⊓ (lastVar (n + 1)).bdMem (liftT2 t)))

lemma isDelta0_isTermsSetMemF {n : ℕ} (t w u : Language.set.Term (α ⊕ Fin n)) :
    (isTermsSetMemF t w u).IsDelta0 :=
  isDelta0_bdExPair _
    (((isDelta0_isNatConstF 0 _).inf (IsDelta0.mem _ _)).sup
      ((isDelta0_isNatConstF 1 _).inf (IsDelta0.mem _ _)))

/-- `T = termsSet t` (with `w = ZFSet.omega`). -/
def isTermsSetF {n : ℕ} (T t w : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll T (isTermsSetMemF (liftT t) (liftT w) (lastVar n)) ⊓
  bdAll w
    (bdEx (liftT T)
      (bdExPair (lastVar (n + 1))
        (isNatConstF 0 (liftT (lastVar (n + 2))) ⊓
          (lastVar (n + 3)).bdEqual (liftT3 (lastVar n))))) ⊓
  bdAll t
    (bdEx (liftT T)
      (bdExPair (lastVar (n + 1))
        (isNatConstF 1 (liftT (lastVar (n + 2))) ⊓
          (lastVar (n + 3)).bdEqual (liftT3 (lastVar n)))))

lemma isDelta0_isTermsSetF {n : ℕ} (T t w : Language.set.Term (α ⊕ Fin n)) :
    (isTermsSetF T t w).IsDelta0 :=
  ((IsDelta0.bdAll _ (isDelta0_isTermsSetMemF _ _ _)).inf
    (IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_bdExPair _
      ((isDelta0_isNatConstF 0 _).inf (IsDelta0.equal _ _)))))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_bdExPair _
      ((isDelta0_isNatConstF 1 _).inf (IsDelta0.equal _ _)))))

lemma realize_isTermsSetF_zfSet {n : ℕ} (T t w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isTermsSetF T t w).Realize v xs ↔
      T.realize (Sum.elim v xs) = termsSet (t.realize (Sum.elim v xs)) := by
  simp only [isTermsSetF, isTermsSetMemF, realize_inf, realize_sup, realize_bdAll, realize_bdEx,
    realize_bdExPair_zfSet, realize_isNatConstF_zfSet, realize_bdEqual, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar,
    realize_liftT, hw]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    ext u
    rw [mem_termsSet_iff]
    constructor
    · intro hu
      obtain ⟨a, b, rfl, ⟨rfl, hb⟩ | ⟨rfl, hb⟩⟩ := h1 u hu
      · obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hb
        exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨b, hb, rfl⟩
    · rintro (⟨k, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨u', hu', _, _, rfl, rfl, rfl⟩ := h2 (zfNat k) (zfNat_mem_omega k)
        exact hu'
      · obtain ⟨u', hu', _, _, rfl, rfl, rfl⟩ := h3 p hp
        exact hu'
  · intro hT
    rw [hT]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u hu
      rcases mem_termsSet_iff.mp hu with ⟨k, rfl⟩ | ⟨p, hp, rfl⟩
      · exact ⟨zfNat 0, zfNat k, rfl, Or.inl ⟨rfl, zfNat_mem_omega k⟩⟩
      · exact ⟨zfNat 1, p, rfl, Or.inr ⟨rfl, hp⟩⟩
    · intro k hk
      obtain ⟨m, rfl⟩ := mem_omega_iff_exists_zfNat.mp hk
      exact ⟨pair (zfNat 0) (zfNat m), mem_termsSet_iff.mpr (Or.inl ⟨m, rfl⟩),
        zfNat 0, zfNat m, rfl, rfl, rfl⟩
    · intro p hp
      exact ⟨pair (zfNat 1) p, mem_termsSet_iff.mpr (Or.inr ⟨p, hp, rfl⟩),
        zfNat 1, p, rfl, rfl, rfl⟩

/-- The set `termsSet t` of term codes over `t` belongs to any inner model containing `t`. -/
lemma termsSet_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {t : ZFSet.{u}} (ht : t ∈ M) : termsSet t ∈ M :=
  hM.isRudimentaryClosed.union_mem
    (hM.isRudimentaryClosed.prod_mem
      (hM.isRudimentaryClosed.singleton_mem (hM.isRudimentaryClosed.natCast_toZFSet_mem 0))
      hM.isRudimentaryClosed.omega_mem)
    (hM.isRudimentaryClosed.prod_mem
      (hM.isRudimentaryClosed.singleton_mem (hM.isRudimentaryClosed.natCast_toZFSet_mem 1)) ht)

/-- `IsTerm m t u`. -/
def isTermF {n : ℕ} (m t u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair u
    ((isNatConstF 0 (liftT (lastVar n)) ⊓ (lastVar (n + 1)).bdMem (liftT2 m)) ⊔
     (isNatConstF 1 (liftT (lastVar n)) ⊓ (lastVar (n + 1)).bdMem (liftT2 t)))

lemma isDelta0_isTermF {n : ℕ} (m t u : Language.set.Term (α ⊕ Fin n)) :
    (isTermF m t u).IsDelta0 :=
  isDelta0_bdExPair _
    (((isDelta0_isNatConstF 0 _).inf (IsDelta0.mem _ _)).sup
      ((isDelta0_isNatConstF 1 _).inf (IsDelta0.mem _ _)))

@[simp] lemma realize_isTermF_zfSet {n : ℕ} (m t u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isTermF m t u).Realize v xs ↔
      IsTerm (m.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs))
        (u.realize (Sum.elim v xs)) := by
  simp only [isTermF, realize_bdExPair_zfSet, realize_sup, realize_inf, realize_isNatConstF_zfSet,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨a, b, hu, ⟨rfl, hb⟩ | ⟨rfl, hb⟩⟩
    · exact Or.inl ⟨b, hb, hu⟩
    · exact Or.inr ⟨b, hb, hu⟩
  · rintro (⟨i, hi, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨zfNat 0, i, hu, Or.inl ⟨rfl, hi⟩⟩
    · exact ⟨zfNat 1, p, hu, Or.inr ⟨rfl, hp⟩⟩

/-- `TermEval m t s u val`. -/
def termEvalF {n : ℕ} (m t s u val : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair u
    ((isNatConstF 0 (liftT (lastVar n)) ⊓ (lastVar (n + 1)).bdMem (liftT2 m) ⊓
        isPairMemF (lastVar (n + 1)) (liftT2 val) (liftT2 s)) ⊔
     (isNatConstF 1 (liftT (lastVar n)) ⊓ (lastVar (n + 1)).bdMem (liftT2 t) ⊓
        (liftT2 val).bdEqual (lastVar (n + 1))))

lemma isDelta0_termEvalF {n : ℕ} (m t s u val : Language.set.Term (α ⊕ Fin n)) :
    (termEvalF m t s u val).IsDelta0 :=
  isDelta0_bdExPair _
    ((((isDelta0_isNatConstF 0 _).inf (IsDelta0.mem _ _)).inf (isDelta0_isPairMemF _ _ _)).sup
      (((isDelta0_isNatConstF 1 _).inf (IsDelta0.mem _ _)).inf (IsDelta0.equal _ _)))

@[simp] lemma realize_termEvalF_zfSet {n : ℕ} (m t s u val : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (termEvalF m t s u val).Realize v xs ↔
      TermEval (m.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs))
        (s.realize (Sum.elim v xs)) (u.realize (Sum.elim v xs)) (val.realize (Sum.elim v xs)) := by
  simp only [termEvalF, realize_bdExPair_zfSet, realize_sup, realize_inf,
    realize_isNatConstF_zfSet, realize_isPairMemF_zfSet, realize_bdEqual, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar,
    realize_liftT]
  constructor
  · rintro ⟨a, b, hu, ⟨⟨rfl, hb⟩, hps⟩ | ⟨⟨rfl, hb⟩, hv⟩⟩
    · exact Or.inl ⟨b, hb, hu, hps⟩
    · exact Or.inr ⟨b, hb, hu, hv⟩
  · rintro (⟨i, hi, hu, hps⟩ | ⟨p, hp, hu, hv⟩)
    · exact ⟨zfNat 0, i, hu, Or.inl ⟨⟨rfl, hi⟩, hps⟩⟩
    · exact ⟨zfNat 1, p, hu, Or.inr ⟨⟨rfl, hp⟩, hv⟩⟩

end ExtraCombinators

end ZFSet

end
