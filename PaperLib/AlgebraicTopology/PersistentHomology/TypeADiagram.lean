module

public import PaperLib.RepresentationTheory.Quiver.OrientedPath
public import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Order.WithBot

import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.FinCases

/-!
# Type-A Interval Barcodes, Persistence Diagrams, and Combinatorial Shifting

Interval barcodes, half-open and closed graded persistence diagrams, Krull–Schmidt classification,
and combinatorial edge shifting for pointwise finite-dimensional representations of
`TauCeti.OrientedPathQuiver N dir` in arbitrary vertex-space universe `t'`, under standard Lean
axioms.

## Main declarations

* `TypeAPersistence.arrow`, `TypeAPersistence.stepHom`: canonical edge and induced linear map at
  `i : Fin N`.
* `TypeAPersistence.intervalIndicator_inj`, `TypeAPersistence.indecEndpoints`,
  `TypeAPersistence.intervalBarcode`: canonical multiset of interval endpoints `(a, b)` (`a ≤ b`)
  classifying pointwise finite-dimensional representations up to isomorphism
  (`TypeAPersistence.nonempty_iso_iff_intervalBarcode_eq`), additive on zero and biproducts,
  matching `{(a.val, b.val)}` on nonempty `intervalRep`, and excluding isomorphism-edge endpoints
  (`TypeAPersistence.mem_intervalBarcode_step_isIso`).
* `TypeAPersistence.gradePair`, `TypeAPersistence.persistenceDiagram`,
  `TypeAPersistence.closedPersistenceDiagram`: half-open persistence diagrams in `ℝ × WithTop ℝ`,
  closed zigzag diagrams in `ℝ × ℝ`, isomorphism invariance, additivity, and combinatorial shifting
  (`TypeAPersistence.persistenceDiagram_eq_of_isIso_stepHom`).
* `TypeAPersistence.whiskerLeftIso`, `TypeAPersistence.whiskerLeftBiproductIso`: left whiskering
  of isomorphisms and finite biproducts along path-category functors.
-/

public noncomputable section

namespace TypeAPersistence

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.OrientedPathQuiver
open scoped BigOperators ZeroObject

universe u t'

/-! ### 1. Canonical Edge Maps and Isomorphism Descent -/

section StepHom

variable {N : ℕ}

/-- Canonical oriented arrow of `OrientedPathQuiver N dir` at edge index `i : Fin N`. -/
@[expose] def arrow (dir : Fin N → Bool) (i : Fin N) :
    Σ u v : OrientedPathQuiver N dir, u ⟶ v :=
  if h : dir i = true then ⟨⟨i.castSucc⟩, ⟨i.succ⟩, forwardArrow i h⟩
  else ⟨⟨i.succ⟩, ⟨i.castSucc⟩, backwardArrow i (Bool.eq_false_iff.mpr h)⟩

/-- Definitional equation for `arrow`. -/
theorem arrow_def (dir : Fin N → Bool) (i : Fin N) :
    arrow dir i =
      if h : dir i = true then ⟨⟨i.castSucc⟩, ⟨i.succ⟩, forwardArrow i h⟩
      else ⟨⟨i.succ⟩, ⟨i.castSucc⟩, backwardArrow i (Bool.eq_false_iff.mpr h)⟩ := rfl

@[simp] theorem arrow_of_true {dir : Fin N → Bool} {i : Fin N} (h : dir i = true) :
    arrow dir i = ⟨⟨i.castSucc⟩, ⟨i.succ⟩, forwardArrow i h⟩ := by rw [arrow_def, dite_eq_left h]

@[simp] theorem arrow_of_false {dir : Fin N → Bool} {i : Fin N} (h : dir i = false) :
    arrow dir i = ⟨⟨i.succ⟩, ⟨i.castSucc⟩, backwardArrow i h⟩ := by
  rw [arrow_def, dite_eq_right (by simp [h])]

/-- Structure morphism of a representation `M` along edge `i : Fin N`. -/
@[expose] def stepHom {k : Type u} [Field k] {dir : Fin N → Bool}
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)) (i : Fin N) :
    M.obj (arrow dir i).1 ⟶ M.obj (arrow dir i).2.1 := M.map (arrow dir i).2.2.toPath

/-- Definitional equation for `stepHom`. -/
theorem stepHom_def {k : Type u} [Field k] {dir : Fin N → Bool}
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)) (i : Fin N) :
    stepHom M i = M.map (arrow dir i).2.2.toPath := rfl

private theorem isIso_map_toPath_of_eq {k : Type u} [Field k] {dir : Fin N → Bool}
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir))
    {a₁ b₁ a₂ b₂ : OrientedPathQuiver N dir} {e₁ : a₁ ⟶ b₁} {e₂ : a₂ ⟶ b₂}
    (h : (⟨a₁, b₁, e₁⟩ : Σ u v : OrientedPathQuiver N dir, u ⟶ v) = ⟨a₂, b₂, e₂⟩) :
    IsIso (M.map e₁.toPath) ↔ IsIso (M.map e₂.toPath) := by cases h; rfl

/-- Characterization of `IsIso (stepHom M i)` for a forward edge `dir i = true`. -/
theorem isIso_stepHom_iff_forward {k : Type u} [Field k] {dir : Fin N → Bool}
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)) {i : Fin N} (h : dir i = true) :
    IsIso (stepHom M i) ↔ IsIso (M.map (forwardArrow i h).toPath) :=
  isIso_map_toPath_of_eq M (arrow_of_true h)

/-- Characterization of `IsIso (stepHom M i)` for a backward edge `dir i = false`. -/
theorem isIso_stepHom_iff_backward {k : Type u} [Field k] {dir : Fin N → Bool}
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)) {i : Fin N} (h : dir i = false) :
    IsIso (stepHom M i) ↔ IsIso (M.map (backwardArrow i h).toPath) :=
  isIso_map_toPath_of_eq M (arrow_of_false h)

/-- An isomorphism of representations preserves isomorphism of every edge structure morphism. -/
theorem isIso_stepHom_iff_of_iso {k : Type u} [Field k] {dir : Fin N → Bool}
    {M M' : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (e : M ≅ M') (i : Fin N) :
    IsIso (stepHom M i) ↔ IsIso (stepHom M' i) := by
  let u : Paths (OrientedPathQuiver N dir) := (arrow dir i).1
  let v : Paths (OrientedPathQuiver N dir) := (arrow dir i).2.1
  have hnat : stepHom M i ≫ e.hom.app v = e.hom.app u ≫ stepHom M' i :=
    e.hom.naturality (arrow dir i).2.2.toPath
  constructor
  · intro _
    have : IsIso (e.hom.app u ≫ stepHom M' i) := by rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_left (e.hom.app u) (stepHom M' i)
  · intro _
    have : IsIso (stepHom M i ≫ e.hom.app v) := by rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right (stepHom M i) (e.hom.app v)

private theorem isIso_map_of_biproduct {k : Type u} [Field k] {dir : Fin N → Bool}
    {ι : Type*} {P : ι → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    [HasBiproduct P] {a b : Paths (OrientedPathQuiver N dir)} (p : a ⟶ b)
    (hiso : IsIso ((⨁ P).map p)) (j : ι) : IsIso ((P j).map p) := by
  let invM := inv ((⨁ P).map p)
  refine ⟨⟨(biproduct.ι P j).app b ≫ invM ≫ (biproduct.π P j).app a, ?_, ?_⟩⟩
  · have hs := congrArg (fun η : P j ⟶ P j ↦ η.app a) (biproduct.ι_π_self P j)
    rw [← Category.assoc, (biproduct.ι P j).naturality p, Category.assoc,
      ← Category.assoc ((⨁ P).map p) invM, IsIso.hom_inv_id, Category.id_comp]; exact hs
  · have hs := congrArg (fun η : P j ⟶ P j ↦ η.app b) (biproduct.ι_π_self P j)
    rw [Category.assoc, Category.assoc, ← (biproduct.π P j).naturality p,
      ← Category.assoc invM ((⨁ P).map p), IsIso.inv_hom_id, Category.id_comp]; exact hs

/-- If edge `i` acts as an isomorphism on a biproduct `⨁ P`, it acts as an isomorphism on each
summand `P j`. -/
theorem isIso_stepHom_of_biproduct {k : Type u} [Field k] {dir : Fin N → Bool}
    {ι : Type*} {P : ι → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} [HasBiproduct P]
    {i : Fin N} (hiso : IsIso (stepHom (⨁ P) i)) (j : ι) : IsIso (stepHom (P j) i) :=
  isIso_map_of_biproduct (arrow dir i).2.2.toPath hiso j

/-- An isomorphism along edge `i` forces equal vertex dimensions at `i.castSucc` and `i.succ`. -/
theorem dimVector_castSucc_eq_succ_of_isIso_stepHom {k : Type u} [Field k] {dir : Fin N → Bool}
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} {i : Fin N}
    (hiso : IsIso (stepHom M i)) : dimVector M ⟨i.castSucc⟩ = dimVector M ⟨i.succ⟩ := by
  rw [dimVector_apply, dimVector_apply]; cases hdir : dir i
  · have := (isIso_stepHom_iff_backward M hdir).mp hiso
    exact (asIso (M.map (backwardArrow i hdir).toPath)).toLinearEquiv.finrank_eq.symm
  · have := (isIso_stepHom_iff_forward M hdir).mp hiso
    exact (asIso (M.map (forwardArrow i hdir).toPath)).toLinearEquiv.finrank_eq

end StepHom

/-! ### 2. Interval Barcodes and Krull–Schmidt Classification -/

section IntervalBarcode

variable {k : Type u} [Field k] {N : ℕ} {dir : Fin N → Bool}

/-- Distinct nonempty closed intervals on `OrientedPathQuiver N dir` have distinct indicator
vectors. -/
theorem intervalIndicator_inj {a b c d : OrientedPathQuiver N dir}
    (hab : a ≤ b) (hcd : c ≤ d) (h : intervalIndicator a b = intervalIndicator c d) :
    a = c ∧ b = d := by
  have hmem : ∀ {x y z : OrientedPathQuiver N dir}, x ≤ y → y ≤ z → intervalIndicator x z y = 1 :=
    fun h1 h2 ↦ by rw [intervalIndicator_apply, ite_eq_left ⟨h1, h2⟩]
  have ha := (congrFun h a).symm.trans (hmem le_rfl hab)
  have hb := (congrFun h b).symm.trans (hmem hab le_rfl)
  have hc := (congrFun h c).trans (hmem le_rfl hcd)
  have hd := (congrFun h d).trans (hmem hcd le_rfl)
  rw [intervalIndicator_apply] at ha hb hc hd
  have hac : c ≤ a ∧ a ≤ d := by by_contra h'; rw [ite_eq_right h'] at ha; norm_num at ha
  have hbd : c ≤ b ∧ b ≤ d := by by_contra h'; rw [ite_eq_right h'] at hb; norm_num at hb
  have hca : a ≤ c ∧ c ≤ b := by by_contra h'; rw [ite_eq_right h'] at hc; norm_num at hc
  have hdb : a ≤ d ∧ d ≤ b := by by_contra h'; rw [ite_eq_right h'] at hd; norm_num at hd
  exact ⟨le_antisymm hca.1 hac.1, le_antisymm hbd.2 hdb.2⟩

private lemma existsUnique_intervalIndicator_of_indecomposable
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hP : Indecomposable P) (hPfin : IsFinDim k _ P) :
    ∃! p : Fin (N + 1) × Fin (N + 1),
      p.1 ≤ p.2 ∧ (fun w ↦ (dimVector P w : ℤ)) = intervalIndicator ⟨p.1⟩ ⟨p.2⟩ := by
  have htits := titsForm_dimVector_eq_one_of_indecomposable
    (posDef_titsForm N dir) P hP hPfin
  obtain ⟨a, b, hab, heq⟩ :=
    (titsForm_eq_one_iff_intervalIndicator _).mp ⟨fun _ ↦ Int.natCast_nonneg _, htits⟩
  refine ⟨(a.val, b.val), ⟨hab, heq⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hcd, hcd_eq⟩
  obtain ⟨hac, hbd⟩ := intervalIndicator_inj hcd hab (hcd_eq.symm.trans heq)
  exact Prod.ext (congrArg OrientedPathQuiver.val hac) (congrArg OrientedPathQuiver.val hbd)

/-- The unique closed interval `(a, b)` (`a ≤ b`) whose indicator equals the dimension vector of an
indecomposable finite-dimensional representation `P` of `OrientedPathQuiver N dir`. -/
def indecEndpoints
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hP : Indecomposable P) (hPfin : IsFinDim k _ P) : Fin (N + 1) × Fin (N + 1) :=
  (existsUnique_intervalIndicator_of_indecomposable hP hPfin).choose

/-- Endpoint ordering for `indecEndpoints`. -/
theorem indecEndpoints_le {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hP : Indecomposable P) (hPfin : IsFinDim k _ P) :
    (indecEndpoints hP hPfin).1 ≤ (indecEndpoints hP hPfin).2 :=
  (existsUnique_intervalIndicator_of_indecomposable hP hPfin).choose_spec.1.1

/-- Dimension-vector characterization of `indecEndpoints`. -/
theorem indecEndpoints_dimVector
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hP : Indecomposable P) (hPfin : IsFinDim k _ P) :
    (fun w ↦ (dimVector P w : ℤ)) =
      intervalIndicator ⟨(indecEndpoints hP hPfin).1⟩ ⟨(indecEndpoints hP hPfin).2⟩ :=
  (existsUnique_intervalIndicator_of_indecomposable hP hPfin).choose_spec.1.2

/-- Uniqueness of `indecEndpoints` from a matching interval indicator. -/
theorem indecEndpoints_eq_of_eq {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hP : Indecomposable P) (hPfin : IsFinDim k _ P) {a b : Fin (N + 1)} (hab : a ≤ b)
    (heq : (fun w ↦ (dimVector P w : ℤ)) = intervalIndicator ⟨a⟩ ⟨b⟩) :
    indecEndpoints hP hPfin = (a, b) :=
  ((existsUnique_intervalIndicator_of_indecomposable hP hPfin).choose_spec.2 (a, b) ⟨hab, heq⟩).symm

/-- Isomorphic indecomposable representations have identical `indecEndpoints`. -/
theorem indecEndpoints_eq_of_iso
    {P R : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hP : Indecomposable P) (hPfin : IsFinDim k _ P)
    (hR : Indecomposable R) (hRfin : IsFinDim k _ R) (hiso : Nonempty (P ≅ R)) :
    indecEndpoints hP hPfin = indecEndpoints hR hRfin := by
  obtain ⟨e⟩ := hiso; refine indecEndpoints_eq_of_eq hP hPfin (indecEndpoints_le hR hRfin) ?_
  rw [dimVector_eq_of_iso e]; exact indecEndpoints_dimVector hR hRfin

/-- Canonical interval barcode of a pointwise finite-dimensional representation of
`OrientedPathQuiver N dir`: the multiset of closed interval endpoints `(a, b)` (`a ≤ b`)
corresponding to its Krull–Schmidt indecomposable summands. -/
def intervalBarcode
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)) (hM : IsFinDim k _ M) :
    Multiset (Fin (N + 1) × Fin (N + 1)) :=
  let hspec := Classical.choose_spec
    (Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M hM))
  Finset.univ.val.map fun i ↦ indecEndpoints (hspec.1 i) (hspec.2.1 i)

private theorem multiset_map_univ_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    (σ : α ≃ β) (f : β → γ) : (Finset.univ.val.map fun a ↦ f (σ a)) = Finset.univ.val.map f := by
  change Finset.univ.val.map (f ∘ σ) = Finset.univ.val.map f
  rw [← Multiset.map_map f σ Finset.univ.val]
  exact congrArg (Multiset.map f) (congrArg Finset.val (Finset.map_univ_equiv σ))

/-- Decomposition-independence of `intervalBarcode`: any finite biproduct decomposition into
indecomposable representations whose dimension vectors match `intervalIndicator` recovers
`intervalBarcode M hM`. -/
theorem intervalBarcode_eq_of_iso_biproduct {ι : Type*} [Fintype ι]
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M)
    (P : ι → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir))
    (hP : ∀ i, Indecomposable (P i)) (e : M ≅ ⨁ P) (f : ι → Fin (N + 1) × Fin (N + 1))
    (hf : ∀ i, (f i).1 ≤ (f i).2 ∧
      (fun w ↦ (dimVector (P i) w : ℤ)) = intervalIndicator ⟨(f i).1⟩ ⟨(f i).2⟩) :
    intervalBarcode M hM = Finset.univ.val.map f := by
  let hspec := Classical.choose_spec
    (Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M hM))
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P' : Fin (Fintype.card ι) → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir) :=
    fun j ↦ P (eqv.symm j)
  have hP' : ∀ j, Indecomposable (P' j) := fun j ↦ hP (eqv.symm j)
  have e' : M ≅ ⨁ P' := e ≪≫ biproduct.whiskerEquiv eqv (fun i ↦ eqToIso (by simp [P']))
  obtain ⟨σ, hσ⟩ := QuiverRep.exists_equiv_iso_of_iso_biproduct hM hspec.2.2.some e' hspec.1 hP'
  have hPfin : ∀ j, IsFinDim k _ (P' j) := fun j ↦ (hM.of_iso e').of_mono (biproduct.ι P' j)
  have hfg : ∀ i, indecEndpoints (hspec.1 i) (hspec.2.1 i) = f (eqv.symm (σ i)) := fun i ↦
    (indecEndpoints_eq_of_iso (hspec.1 i) (hspec.2.1 i) (hP' (σ i)) (hPfin (σ i)) (hσ i)).trans
      (indecEndpoints_eq_of_eq (hP' (σ i)) (hPfin (σ i)) (hf (eqv.symm (σ i))).1
        (hf (eqv.symm (σ i))).2)
  change (Finset.univ.val.map fun i ↦ indecEndpoints (hspec.1 i) (hspec.2.1 i)) =
    Finset.univ.val.map f
  rw [Multiset.map_congr rfl fun i _ ↦ hfg i]
  exact multiset_map_univ_equiv (σ.trans eqv.symm) f

/-- The interval barcode of an indecomposable representation with interval indicator `[a, b]` is
the singleton `{(a, b)}`. -/
theorem intervalBarcode_of_indecomposable
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hP : Indecomposable P) (hPfin : IsFinDim k _ P) {a b : Fin (N + 1)} (hab : a ≤ b)
    (hdv : (fun w ↦ (dimVector P w : ℤ)) = intervalIndicator ⟨a⟩ ⟨b⟩) :
    intervalBarcode P hPfin = {(a, b)} := by
  let qp : Fin 1 → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir) := fun _ ↦ P
  rw [intervalBarcode_eq_of_iso_biproduct hPfin qp (fun _ ↦ hP)
    (biproductUniqueIso qp).symm (fun _ ↦ (a, b)) (fun _ ↦ ⟨hab, hdv⟩)]; simp

/-- Every interval `(a, b)` in `intervalBarcode M hM` satisfies `a ≤ b`. -/
theorem intervalBarcode_le
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M)
    {a b : Fin (N + 1)} (hab : (a, b) ∈ intervalBarcode M hM) : a ≤ b := by
  let hspec := Classical.choose_spec
    (Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M hM))
  change (a, b) ∈ Finset.univ.val.map (fun i ↦ indecEndpoints (hspec.1 i) (hspec.2.1 i)) at hab
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hab
  have hle := indecEndpoints_le (hspec.1 i) (hspec.2.1 i); rw [hi] at hle; exact hle

private lemma multiset_count_map_univ {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (x : γ) (φ : ι → γ) :
    Multiset.count x (Finset.univ.val.map φ) =
      @Fintype.card {i : ι // φ i = x} (Subtype.fintype (fun i ↦ φ i = x)) := by
  classical
  rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private lemma equiv_of_multiset_map_univ_eq {α β γ : Type*} [Fintype α] [Fintype β]
    {f : α → γ} {g : β → γ} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : α ≃ β, ∀ a, f a = g (σ a) := by
  classical
  have hcard : ∀ x : γ, Fintype.card {a : α // f a = x} = Fintype.card {b : β // g b = x} :=
    fun x ↦ by
      have hc := congrArg (Multiset.count x) h
      rwa [multiset_count_map_univ x f, multiset_count_map_univ x g] at hc
  let e : ∀ x : γ, {a : α // f a = x} ≃ {b : β // g b = x} :=
    fun x ↦ Fintype.equivOfCardEq (hcard x)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),
    fun a ↦ ((e (f a) ⟨a, rfl⟩).2).symm⟩

/-- Isomorphic representations have identical interval barcodes. -/
theorem intervalBarcode_eq_of_iso
    {M M' : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hM : IsFinDim k _ M) (hM' : IsFinDim k _ M') (hiso : Nonempty (M ≅ M')) :
    intervalBarcode M hM = intervalBarcode M' hM' := by
  obtain ⟨e⟩ := hiso
  let spec := Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M' hM')
  let hspec := Classical.choose_spec spec
  exact intervalBarcode_eq_of_iso_biproduct hM (Classical.choose spec) hspec.1
    (e ≪≫ hspec.2.2.some) (fun j ↦ indecEndpoints (hspec.1 j) (hspec.2.1 j))
    (fun j ↦ ⟨indecEndpoints_le (hspec.1 j) (hspec.2.1 j),
      indecEndpoints_dimVector (hspec.1 j) (hspec.2.1 j)⟩)

/-- **Complete Krull–Schmidt classification**: two pointwise finite-dimensional representations of
`OrientedPathQuiver N dir` are isomorphic if and only if their interval barcodes coincide. -/
theorem nonempty_iso_iff_intervalBarcode_eq
    {M M' : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hM : IsFinDim k _ M) (hM' : IsFinDim k _ M') :
    Nonempty (M ≅ M') ↔ intervalBarcode M hM = intervalBarcode M' hM' := by
  refine ⟨intervalBarcode_eq_of_iso hM hM', fun hbar ↦ ?_⟩
  let specM := Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M hM)
  let P := Classical.choose specM; let hspecM := Classical.choose_spec specM
  let specM' := Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M' hM')
  let R := Classical.choose specM'; let hspecM' := Classical.choose_spec specM'
  change Finset.univ.val.map (fun i ↦ indecEndpoints (hspecM.1 i) (hspecM.2.1 i)) =
      Finset.univ.val.map (fun j ↦ indecEndpoints (hspecM'.1 j) (hspecM'.2.1 j)) at hbar
  obtain ⟨σ, hσ⟩ := equiv_of_multiset_map_univ_eq hbar
  have hiso : ∀ i, Nonempty (P i ≅ R (σ i)) := fun i ↦ by
    have hdim : dimVector (P i) = dimVector (R (σ i)) := funext fun w ↦ by
      have h1 := congrFun (indecEndpoints_dimVector (hspecM.1 i) (hspecM.2.1 i)) w
      have h2 := congrFun (indecEndpoints_dimVector (hspecM'.1 (σ i)) (hspecM'.2.1 (σ i))) w
      rw [hσ i] at h1; exact Int.ofNat.inj (h1.trans h2.symm)
    exact nonempty_iso_of_dimVector_eq_of_indecomposable
      (posDef_titsForm N dir) (P i) (R (σ i))
      (hspecM.1 i) (hspecM'.1 (σ i)) (hspecM.2.1 i) (hspecM'.2.1 (σ i)) hdim
  exact ⟨hspecM.2.2.some ≪≫ biproduct.whiskerEquiv σ (fun i ↦ (hiso i).some.symm) ≪≫
    hspecM'.2.2.some.symm⟩

/-- The zero representation is pointwise finite-dimensional. -/
theorem isFinDim_zero :
    IsFinDim k (OrientedPathQuiver N dir) (0 : QuiverRep.{u, 0, 0, t'} k _) := by
  rw [isFinDim_iff]; intro v
  let : Subsingleton ((0 : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)).obj v) :=
    ModuleCat.subsingleton_of_isZero (Functor.zero_obj v)
  infer_instance

/-- The binary biproduct of pointwise finite-dimensional representations is pointwise
finite-dimensional. -/
theorem isFinDim_biprod {M M' : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hM : IsFinDim k _ M) (hM' : IsFinDim k _ M') : IsFinDim k _ (M ⊞ M') := by
  rw [isFinDim_iff] at hM hM' ⊢; intro v; let := hM v; let := hM' v
  let E := (evaluation (Paths (OrientedPathQuiver N dir)) (ModuleCat k)).obj v
  let : PreservesBinaryBiproduct M M' E := preservesBinaryBiproduct_of_preservesBiproduct E M M'
  exact Module.Finite.equiv
    (E.mapBiprod M M' ≪≫ ModuleCat.biprodIsoProd (M.obj v) (M'.obj v)).toLinearEquiv.symm

/-- The interval barcode of the zero representation is empty. -/
@[simp] theorem intervalBarcode_zero
    (h0 : IsFinDim k _ (0 : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir))) :
    intervalBarcode (0 : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)) h0 = 0 := by
  let P₀ : Fin 0 → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir) := Fin.elim0
  have hz : IsZero (⨁ P₀) :=
    (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ (fun j ↦ Fin.elim0 j))
  rw [intervalBarcode_eq_of_iso_biproduct h0 P₀ (fun j ↦ Fin.elim0 j)
    ((isZero_zero _).iso hz) Fin.elim0 (fun j ↦ Fin.elim0 j)]; rfl

private noncomputable def biprodBiproductIsoSum {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (P₁ : ι₁ → C) (P₂ : ι₂ → C) :
    (⨁ P₁) ⊞ (⨁ P₂) ≅ ⨁ Sum.elim P₁ P₂ where
  hom := biprod.desc
    (biproduct.desc fun i ↦
      eqToHom (Sum.elim_inl P₁ P₂ i).symm ≫ biproduct.ι (Sum.elim P₁ P₂) (Sum.inl i))
    (biproduct.desc fun j ↦
      eqToHom (Sum.elim_inr P₁ P₂ j).symm ≫ biproduct.ι (Sum.elim P₁ P₂) (Sum.inr j))
  inv := biprod.lift
    (biproduct.lift fun i ↦
      biproduct.π (Sum.elim P₁ P₂) (Sum.inl i) ≫ eqToHom (Sum.elim_inl P₁ P₂ i))
    (biproduct.lift fun j ↦
      biproduct.π (Sum.elim P₁ P₂) (Sum.inr j) ≫ eqToHom (Sum.elim_inr P₁ P₂ j))
  hom_inv_id := by
    classical
    apply biprod.hom_ext'
    · apply biproduct.hom_ext'; intro a; apply biprod.hom_ext
      · apply biproduct.hom_ext; intro b
        simp only [Category.assoc, biprod.inl_desc_assoc, biproduct.ι_desc_assoc,
          biprod.lift_fst, biproduct.lift_π, biprod.inl_fst, Category.comp_id]
        by_cases h : a = b
        · subst h; rw [biproduct.ι_π_self_assoc, biproduct.ι_π_self, eqToHom_trans, eqToHom_refl]
        · rw [biproduct.ι_π_ne_assoc _ (by simp [h]), zero_comp, comp_zero, biproduct.ι_π_ne _ h]
      · apply biproduct.hom_ext; intro b
        simp only [Category.assoc, biprod.inl_desc_assoc, biproduct.ι_desc_assoc,
          biprod.lift_snd, biproduct.lift_π, biprod.inl_snd, Category.comp_id, zero_comp, comp_zero]
        rw [biproduct.ι_π_ne_assoc _ (by simp), zero_comp, comp_zero]
    · apply biproduct.hom_ext'; intro a; apply biprod.hom_ext
      · apply biproduct.hom_ext; intro b
        simp only [Category.assoc, biprod.inr_desc_assoc, biproduct.ι_desc_assoc,
          biprod.lift_fst, biproduct.lift_π, biprod.inr_fst, Category.comp_id, zero_comp, comp_zero]
        rw [biproduct.ι_π_ne_assoc _ (by simp), zero_comp, comp_zero]
      · apply biproduct.hom_ext; intro b
        simp only [Category.assoc, biprod.inr_desc_assoc, biproduct.ι_desc_assoc,
          biprod.lift_snd, biproduct.lift_π, biprod.inr_snd, Category.comp_id]
        by_cases h : a = b
        · subst h; rw [biproduct.ι_π_self_assoc, biproduct.ι_π_self, eqToHom_trans, eqToHom_refl]
        · rw [biproduct.ι_π_ne_assoc _ (by simp [h]), zero_comp, comp_zero, biproduct.ι_π_ne _ h]
  inv_hom_id := by
    classical
    have h1 : (biproduct.lift fun i ↦
          biproduct.π (Sum.elim P₁ P₂) (Sum.inl i) ≫ eqToHom (Sum.elim_inl P₁ P₂ i)) ≫
        (biproduct.desc fun i ↦
          eqToHom (Sum.elim_inl P₁ P₂ i).symm ≫ biproduct.ι (Sum.elim P₁ P₂) (Sum.inl i)) =
        ∑ i : ι₁, biproduct.π (Sum.elim P₁ P₂) (Sum.inl i) ≫
          biproduct.ι (Sum.elim P₁ P₂) (Sum.inl i) := by
      rw [biproduct.lift_desc]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h2 : (biproduct.lift fun j ↦
          biproduct.π (Sum.elim P₁ P₂) (Sum.inr j) ≫ eqToHom (Sum.elim_inr P₁ P₂ j)) ≫
        (biproduct.desc fun j ↦
          eqToHom (Sum.elim_inr P₁ P₂ j).symm ≫ biproduct.ι (Sum.elim P₁ P₂) (Sum.inr j)) =
        ∑ j : ι₂, biproduct.π (Sum.elim P₁ P₂) (Sum.inr j) ≫
          biproduct.ι (Sum.elim P₁ P₂) (Sum.inr j) := by
      rw [biproduct.lift_desc]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [biprod.lift_desc, h1, h2]
    have hsum := (Fintype.sum_sum_type (fun x : ι₁ ⊕ ι₂ ↦
      biproduct.π (Sum.elim P₁ P₂) x ≫ biproduct.ι (Sum.elim P₁ P₂) x)).symm
    exact hsum.trans (biproduct.total (f := Sum.elim P₁ P₂))

/-- The interval barcode is additive on binary biproducts. -/
theorem intervalBarcode_biprod
    {M M' : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hM : IsFinDim k _ M) (hM' : IsFinDim k _ M') (hMM' : IsFinDim k _ (M ⊞ M')) :
    intervalBarcode (M ⊞ M') hMM' = intervalBarcode M hM + intervalBarcode M' hM' := by
  classical
  let n := Classical.choose (QuiverRep.exists_indecomposable_iso_biproduct M hM)
  let specM := Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M hM)
  let hspecM := Classical.choose_spec specM
  let m := Classical.choose (QuiverRep.exists_indecomposable_iso_biproduct M' hM')
  let specM' := Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M' hM')
  let hspecM' := Classical.choose_spec specM'
  let f : Fin n ⊕ Fin m → Fin (N + 1) × Fin (N + 1) :=
    Sum.elim (fun i ↦ indecEndpoints (hspecM.1 i) (hspecM.2.1 i))
      (fun j ↦ indecEndpoints (hspecM'.1 j) (hspecM'.2.1 j))
  have e : M ⊞ M' ≅ ⨁ Sum.elim (Classical.choose specM) (Classical.choose specM') :=
    biprod.mapIso hspecM.2.2.some hspecM'.2.2.some ≪≫ biprodBiproductIsoSum _ _
  have hf : ∀ x, (f x).1 ≤ (f x).2 ∧
      (fun w ↦ (dimVector (Sum.elim (Classical.choose specM) (Classical.choose specM') x) w : ℤ)) =
        intervalIndicator ⟨(f x).1⟩ ⟨(f x).2⟩ := by
    rintro (i | j)
    · exact ⟨indecEndpoints_le (hspecM.1 i) (hspecM.2.1 i),
        indecEndpoints_dimVector (hspecM.1 i) (hspecM.2.1 i)⟩
    · exact ⟨indecEndpoints_le (hspecM'.1 j) (hspecM'.2.1 j),
        indecEndpoints_dimVector (hspecM'.1 j) (hspecM'.2.1 j)⟩
  rw [intervalBarcode_eq_of_iso_biproduct hMM' _ (Sum.rec hspecM.1 hspecM'.1) e f hf]
  have huniv : (Finset.univ : Finset (Fin n ⊕ Fin m)).val =
      (Finset.univ.val.map Sum.inl) + (Finset.univ.val.map Sum.inr) := by
    ext x; rcases x with i | j
    · have h1 := Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin n ⊕ Fin m)).nodup
        (Finset.mem_def.mp (Finset.mem_univ (Sum.inl i)))
      have h2 := Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin n)).nodup
        (Finset.mem_def.mp (Finset.mem_univ i))
      have h3 : Multiset.count (Sum.inl i) ((Finset.univ : Finset (Fin m)).val.map Sum.inr) = 0 :=
        Multiset.count_eq_zero.mpr (by simp)
      rw [Multiset.count_add, Multiset.count_map_eq_count' _ _ Sum.inl_injective, h1, h2, h3]
    · have h1 := Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin n ⊕ Fin m)).nodup
        (Finset.mem_def.mp (Finset.mem_univ (Sum.inr j)))
      have h2 := Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin m)).nodup
        (Finset.mem_def.mp (Finset.mem_univ j))
      have h3 : Multiset.count (Sum.inr j) ((Finset.univ : Finset (Fin n)).val.map Sum.inl) = 0 :=
        Multiset.count_eq_zero.mpr (by simp)
      rw [Multiset.count_add, Multiset.count_map_eq_count' _ _ Sum.inr_injective, h1, h2, h3]
  change Finset.univ.val.map f =
    Finset.univ.val.map (fun i ↦ indecEndpoints (hspecM.1 i) (hspecM.2.1 i)) +
      Finset.univ.val.map (fun j ↦ indecEndpoints (hspecM'.1 j) (hspecM'.2.1 j))
  rw [huniv, Multiset.map_add, Multiset.map_map, Multiset.map_map]; rfl

private noncomputable def biproductFinSuccIsoBiprod {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    {n : ℕ} (P : Fin (n + 1) → C) :
    (⨁ P) ≅ (⨁ fun j : Fin n ↦ P j.castSucc) ⊞ P (Fin.last n) where
  hom := biproduct.desc (Fin.lastCases biprod.inr
    (fun j ↦ biproduct.ι (fun j' : Fin n ↦ P j'.castSucc) j ≫ biprod.inl))
  inv := biprod.desc (biproduct.desc fun j ↦ biproduct.ι P j.castSucc) (biproduct.ι P (Fin.last n))
  hom_inv_id := by
    apply biproduct.hom_ext'; intro x; refine Fin.lastCases ?_ (fun j ↦ ?_) x <;> simp
  inv_hom_id := by apply biprod.hom_ext' <;> [apply biproduct.hom_ext'; skip] <;> simp

private theorem intervalBarcode_biproduct_fin : ∀ {n : ℕ}
    (P : Fin n → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir))
    (hP : ∀ i, IsFinDim k _ (P i)) (hbip : IsFinDim k _ (⨁ P)),
    intervalBarcode (⨁ P) hbip = ∑ i : Fin n, intervalBarcode (P i) (hP i)
  | 0, P, hP, hbip => by
    have hz : IsZero (⨁ P) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ (fun j ↦ Fin.elim0 j))
    rw [intervalBarcode_eq_of_iso hbip isFinDim_zero ⟨hz.iso (isZero_zero _)⟩, intervalBarcode_zero]
    simp
  | n + 1, P, hP, hbip => by
    have hinit := isFinDim_biproduct _ fun j : Fin n ↦ hP j.castSucc
    rw [intervalBarcode_eq_of_iso hbip (isFinDim_biprod hinit (hP (Fin.last n)))
        ⟨biproductFinSuccIsoBiprod P⟩, intervalBarcode_biprod hinit (hP (Fin.last n)),
      intervalBarcode_biproduct_fin (fun j ↦ P j.castSucc) (fun j ↦ hP j.castSucc) hinit,
      Fin.sum_univ_castSucc]

/-- The interval barcode is additive on arbitrary finite biproducts. -/
theorem intervalBarcode_biproduct {ι : Type*} [Fintype ι]
    (P : ι → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir))
    (hP : ∀ i, IsFinDim k _ (P i)) (hbip : IsFinDim k _ (⨁ P)) :
    intervalBarcode (⨁ P) hbip = ∑ i : ι, intervalBarcode (P i) (hP i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Q : Fin (Fintype.card ι) → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir) :=
    fun j ↦ P (e.symm j)
  have hQ : ∀ j, IsFinDim k _ (Q j) := fun j ↦ hP (e.symm j)
  have hQbip : IsFinDim k _ (⨁ Q) := isFinDim_biproduct Q hQ
  have eiso : (⨁ P) ≅ (⨁ Q) := biproduct.whiskerEquiv e (fun i ↦ eqToIso (by simp [Q]))
  rw [intervalBarcode_eq_of_iso hbip hQbip ⟨eiso⟩, intervalBarcode_biproduct_fin Q hQ hQbip]
  exact (Fintype.sum_equiv e (fun i ↦ intervalBarcode (P i) (hP i))
    (fun j ↦ intervalBarcode (Q j) (hQ j)) (fun i ↦ by simp [Q])).symm

/-- The interval barcode of an interval representation `intervalRep k dir a b` is the singleton
`{(a.val, b.val)}` when `a ≤ b` and `0` otherwise. -/
@[simp] theorem intervalBarcode_intervalRep (a b : OrientedPathQuiver N dir) :
    intervalBarcode (intervalRep k dir a b) (isFinDim_intervalRep k dir a b) =
      if a ≤ b then {(a.val, b.val)} else 0 := by
  by_cases hab : a ≤ b
  · rw [ite_eq_left hab]
    exact intervalBarcode_of_indecomposable (indecomposable_intervalRep hab)
      (isFinDim_intervalRep k dir a b) hab (dimVector_intervalRep k dir a b)
  · rw [ite_eq_right hab]
    have hz : IsZero (intervalRep k dir a b) := (Functor.isZero_iff _).mpr fun v ↦
      isZero_intervalRep_obj k dir a b fun h ↦ hab (h.1.trans h.2)
    rw [intervalBarcode_eq_of_iso (isFinDim_intervalRep k dir a b) isFinDim_zero
        ⟨hz.iso (isZero_zero _)⟩, intervalBarcode_zero]

/-- **Isomorphism-edge obstruction**: if edge `i` acts as an isomorphism in `M`, then no interval
`(a, b)` in `intervalBarcode M hM` can start at `i.succ` or end at `i.castSucc`. -/
theorem mem_intervalBarcode_step_isIso
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M)
    {a b : Fin (N + 1)} (hab : (a, b) ∈ intervalBarcode M hM)
    {i : Fin N} (hiso : IsIso (stepHom M i)) : a ≠ i.succ ∧ b ≠ i.castSucc := by
  let spec := Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M hM)
  let hspec := Classical.choose_spec spec
  change (a, b) ∈ Finset.univ.val.map (fun j ↦ indecEndpoints (hspec.1 j) (hspec.2.1 j)) at hab
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hab
  have hdim_eq := dimVector_castSucc_eq_succ_of_isIso_stepHom
    (isIso_stepHom_of_biproduct ((isIso_stepHom_iff_of_iso hspec.2.2.some i).mp hiso) j)
  have hle : a ≤ b := intervalBarcode_le hM (by
    change (a, b) ∈ Finset.univ.val.map (fun l ↦ indecEndpoints (hspec.1 l) (hspec.2.1 l))
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_def.mp (Finset.mem_univ _), hj⟩)
  have hdv_a : (fun w ↦ (dimVector (Classical.choose spec j) w : ℤ)) =
      intervalIndicator ⟨a⟩ ⟨b⟩ := by rw [indecEndpoints_dimVector (hspec.1 j) (hspec.2.1 j), hj]
  have hc : intervalIndicator (⟨a⟩ : OrientedPathQuiver N dir) ⟨b⟩ ⟨i.castSucc⟩ =
      intervalIndicator (⟨a⟩ : OrientedPathQuiver N dir) ⟨b⟩ ⟨i.succ⟩ := by
    rw [← congrFun hdv_a ⟨i.castSucc⟩, ← congrFun hdv_a ⟨i.succ⟩, hdim_eq]
  rw [intervalIndicator_apply, intervalIndicator_apply] at hc
  constructor
  · intro ha; have : a.val = i.val + 1 := congrArg Fin.val ha
    have hf : ¬ ((⟨a⟩ : OrientedPathQuiver N dir) ≤ ⟨i.castSucc⟩ ∧
        (⟨i.castSucc⟩ : OrientedPathQuiver N dir) ≤ ⟨b⟩) := by
      change ¬ (a.val ≤ i.val ∧ i.val ≤ b.val); omega
    have ht : (⟨a⟩ : OrientedPathQuiver N dir) ≤ ⟨i.succ⟩ ∧
        (⟨i.succ⟩ : OrientedPathQuiver N dir) ≤ ⟨b⟩ := by
      change a.val ≤ i.val + 1 ∧ i.val + 1 ≤ b.val; have : a.val ≤ b.val := hle; omega
    rw [ite_eq_right hf, ite_eq_left ht] at hc; norm_num at hc
  · intro hb; have : b.val = i.val := congrArg Fin.val hb
    have ht : (⟨a⟩ : OrientedPathQuiver N dir) ≤ ⟨i.castSucc⟩ ∧
        (⟨i.castSucc⟩ : OrientedPathQuiver N dir) ≤ ⟨b⟩ := by
      change a.val ≤ i.val ∧ i.val ≤ b.val; have : a.val ≤ b.val := hle; omega
    have hf : ¬ ((⟨a⟩ : OrientedPathQuiver N dir) ≤ ⟨i.succ⟩ ∧
        (⟨i.succ⟩ : OrientedPathQuiver N dir) ≤ ⟨b⟩) := by
      change ¬ (a.val ≤ i.val + 1 ∧ i.val + 1 ≤ b.val); omega
    rw [ite_eq_left ht, ite_eq_right hf] at hc; norm_num at hc

end IntervalBarcode

/-! ### 3. Persistence Diagrams and Combinatorial Shifting -/

section PersistenceDiagram

variable {k : Type u} [Field k] {N : ℕ} {dir : Fin N → Bool}

/-- Half-open grade map sending a discrete interval `(a, b)` to `(t a, t (b + 1))` when `b < N`
and `(t a, ⊤)` when `b = N`. -/
@[expose] def gradePair (t : Fin (N + 1) → ℝ) (p : Fin (N + 1) × Fin (N + 1)) :
    ℝ × WithTop ℝ :=
  (t p.1, if h : p.2.val + 1 < N + 1 then (t ⟨p.2.val + 1, h⟩ : WithTop ℝ) else ⊤)

/-- Definitional equation for `gradePair`. -/
theorem gradePair_def (t : Fin (N + 1) → ℝ) (p : Fin (N + 1) × Fin (N + 1)) :
    gradePair t p =
      (t p.1, if h : p.2.val + 1 < N + 1 then (t ⟨p.2.val + 1, h⟩ : WithTop ℝ) else ⊤) := rfl

@[simp] theorem gradePair_fst (t : Fin (N + 1) → ℝ) (p : Fin (N + 1) × Fin (N + 1)) :
    (gradePair t p).1 = t p.1 := rfl

@[simp] theorem gradePair_snd_last (t : Fin (N + 1) → ℝ) (a : Fin (N + 1)) :
    (gradePair t (a, Fin.last N)).2 = ⊤ := by rw [gradePair_def]; exact dite_eq_right (by simp)

/-- Evaluation of the second coordinate of `gradePair` at a non-final index `b.val < N`. -/
theorem gradePair_snd_of_lt (t : Fin (N + 1) → ℝ) (a : Fin (N + 1))
    {b : Fin (N + 1)} (hb : b.val < N) :
    (gradePair t (a, b)).2 = (t ⟨b.val + 1, Nat.succ_lt_succ hb⟩ : WithTop ℝ) := by
  rw [gradePair_def]; exact dite_eq_left (Nat.succ_lt_succ hb)

@[simp] theorem gradePair_snd_castSucc {M : ℕ} (t : Fin (M + 2) → ℝ) (a : Fin (M + 2))
    (j : Fin (M + 1)) : (gradePair t (a, j.castSucc)).2 = (t j.succ : WithTop ℝ) := by
  rw [gradePair_snd_of_lt t a j.isLt]; rfl

/-- Graded half-open persistence diagram of `M` in `ℝ × WithTop ℝ`, omitting diagonal `(r, r)`
points while preserving essential points `(r, ⊤)`. -/
def persistenceDiagram (t : Fin (N + 1) → ℝ)
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M) :
    Multiset (ℝ × WithTop ℝ) := by
  classical
  exact ((intervalBarcode M hM).map (gradePair t)).filter fun q ↦ q.1 ≠ q.2

/-- Definitional equation for `persistenceDiagram`. -/
theorem persistenceDiagram_def (t : Fin (N + 1) → ℝ)
    [DecidablePred fun q : ℝ × WithTop ℝ ↦ (q.1 : WithTop ℝ) ≠ q.2]
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M) :
    persistenceDiagram t hM =
      ((intervalBarcode M hM).map (gradePair t)).filter fun q ↦ (q.1 : WithTop ℝ) ≠ q.2 :=
  congrArg (fun inst : DecidablePred (fun q : ℝ × WithTop ℝ ↦ (q.1 : WithTop ℝ) ≠ q.2) ↦
    @Multiset.filter (ℝ × WithTop ℝ) (fun q ↦ (q.1 : WithTop ℝ) ≠ q.2) inst
      ((intervalBarcode M hM).map (gradePair t))) (Subsingleton.elim _ _)

/-- Closed zigzag persistence diagram of `M` in `ℝ × ℝ`, recording `(t a, t b)` for each
interval `(a, b)` in `intervalBarcode M hM`. -/
@[expose] def closedPersistenceDiagram (t : Fin (N + 1) → ℝ)
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M) :
    Multiset (ℝ × ℝ) := (intervalBarcode M hM).map fun p ↦ (t p.1, t p.2)

/-- Definitional equation for `closedPersistenceDiagram`. -/
theorem closedPersistenceDiagram_def (t : Fin (N + 1) → ℝ)
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M) :
    closedPersistenceDiagram t hM = (intervalBarcode M hM).map fun p ↦ (t p.1, t p.2) := rfl

/-- Isomorphic representations have identical half-open persistence diagrams. -/
theorem persistenceDiagram_eq_of_iso (t : Fin (N + 1) → ℝ)
    {M M' : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hM : IsFinDim k _ M) (hM' : IsFinDim k _ M') (hiso : Nonempty (M ≅ M')) :
    persistenceDiagram t hM = persistenceDiagram t hM' := by
  classical
  rw [persistenceDiagram_def, persistenceDiagram_def, intervalBarcode_eq_of_iso hM hM' hiso]

/-- Isomorphic representations have identical closed zigzag persistence diagrams. -/
theorem closedPersistenceDiagram_eq_of_iso (t : Fin (N + 1) → ℝ)
    {M M' : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hM : IsFinDim k _ M) (hM' : IsFinDim k _ M') (hiso : Nonempty (M ≅ M')) :
    closedPersistenceDiagram t hM = closedPersistenceDiagram t hM' := by
  rw [closedPersistenceDiagram_def, closedPersistenceDiagram_def,
    intervalBarcode_eq_of_iso hM hM' hiso]

@[simp] theorem persistenceDiagram_zero (t : Fin (N + 1) → ℝ)
    (h0 : IsFinDim k _ (0 : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir))) :
    persistenceDiagram t h0 = 0 := by
  classical
  simp [persistenceDiagram_def]

@[simp] theorem closedPersistenceDiagram_zero (t : Fin (N + 1) → ℝ)
    (h0 : IsFinDim k _ (0 : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir))) :
    closedPersistenceDiagram t h0 = 0 := by simp [closedPersistenceDiagram_def]

private theorem multiset_filter_sum {α ι : Type*} (p : α → Prop) [DecidablePred p]
    (s : Finset ι) (f : ι → Multiset α) : (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Multiset.filter_add, ih, Finset.sum_insert hi]

private theorem multiset_map_sum {α β ι : Type*} (φ : α → β) (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).map φ = ∑ i ∈ s, (f i).map φ := map_sum (Multiset.mapAddMonoidHom φ) f s

/-- Half-open persistence diagrams are additive on binary biproducts. -/
theorem persistenceDiagram_biprod (t : Fin (N + 1) → ℝ)
    {M M' : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hM : IsFinDim k _ M) (hM' : IsFinDim k _ M') (hMM' : IsFinDim k _ (M ⊞ M')) :
    persistenceDiagram t hMM' = persistenceDiagram t hM + persistenceDiagram t hM' := by
  classical
  simp [persistenceDiagram_def, intervalBarcode_biprod hM hM' hMM', Multiset.filter_add]

/-- Closed persistence diagrams are additive on binary biproducts. -/
theorem closedPersistenceDiagram_biprod (t : Fin (N + 1) → ℝ)
    {M M' : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hM : IsFinDim k _ M) (hM' : IsFinDim k _ M') (hMM' : IsFinDim k _ (M ⊞ M')) :
    closedPersistenceDiagram t hMM' =
      closedPersistenceDiagram t hM + closedPersistenceDiagram t hM' := by
  simp [closedPersistenceDiagram_def, intervalBarcode_biprod hM hM' hMM']

/-- Half-open persistence diagrams are additive on arbitrary finite biproducts. -/
theorem persistenceDiagram_biproduct (t : Fin (N + 1) → ℝ) {ι : Type*} [Fintype ι]
    (P : ι → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir))
    (hP : ∀ i, IsFinDim k _ (P i)) (hbip : IsFinDim k _ (⨁ P)) :
    persistenceDiagram t hbip = ∑ i : ι, persistenceDiagram t (hP i) := by
  classical
  simp_rw [persistenceDiagram_def]
  rw [intervalBarcode_biproduct P hP hbip, multiset_map_sum, multiset_filter_sum]

/-- Closed persistence diagrams are additive on arbitrary finite biproducts. -/
theorem closedPersistenceDiagram_biproduct (t : Fin (N + 1) → ℝ) {ι : Type*} [Fintype ι]
    (P : ι → QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir))
    (hP : ∀ i, IsFinDim k _ (P i)) (hbip : IsFinDim k _ (⨁ P)) :
    closedPersistenceDiagram t hbip = ∑ i : ι, closedPersistenceDiagram t (hP i) := by
  simp_rw [closedPersistenceDiagram_def]; rw [intervalBarcode_biproduct P hP hbip, multiset_map_sum]

@[simp] theorem persistenceDiagram_intervalRep (t : Fin (N + 1) → ℝ)
    (a b : OrientedPathQuiver N dir) :
    persistenceDiagram t (isFinDim_intervalRep k dir a b) =
      if a ≤ b ∧ (gradePair t (a.val, b.val)).1 ≠ (gradePair t (a.val, b.val)).2
      then {gradePair t (a.val, b.val)} else 0 := by
  classical
  rw [persistenceDiagram_def, intervalBarcode_intervalRep]
  by_cases hab : a ≤ b
  · rw [ite_eq_left hab, Multiset.map_singleton, Multiset.filter_singleton]
    by_cases hne : (gradePair t (a.val, b.val)).1 ≠ (gradePair t (a.val, b.val)).2
    · rw [ite_eq_left hne, ite_eq_left ⟨hab, hne⟩]
    · rw [ite_eq_right hne, ite_eq_right (fun h ↦ hne h.2)]; rfl
  · rw [ite_eq_right hab, Multiset.map_zero, Multiset.filter_zero,
      ite_eq_right (fun h ↦ hab h.1)]

@[simp] theorem closedPersistenceDiagram_intervalRep (t : Fin (N + 1) → ℝ)
    (a b : OrientedPathQuiver N dir) :
    closedPersistenceDiagram t (isFinDim_intervalRep k dir a b) =
      if a ≤ b then {(t a.val, t b.val)} else 0 := by
  rw [closedPersistenceDiagram_def, intervalBarcode_intervalRep]; split_ifs <;> simp

/-- **Combinatorial Shifting Lemma**: if edge `i` acts as an isomorphism in `M` and `t'` agrees
with `t` everywhere except possibly at `i.succ`, then `persistenceDiagram t' hM = persistenceDiagram
t hM`. -/
theorem persistenceDiagram_eq_of_isIso_stepHom
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M)
    {i : Fin N} (hiso : IsIso (stepHom M i))
    {t t' : Fin (N + 1) → ℝ} (ht : ∀ j : Fin (N + 1), j ≠ i.succ → t' j = t j) :
    persistenceDiagram t' hM = persistenceDiagram t hM := by
  classical
  rw [persistenceDiagram_def, persistenceDiagram_def]
  have hmap : (intervalBarcode M hM).map (gradePair t') =
      (intervalBarcode M hM).map (gradePair t) := by
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    obtain ⟨ha, hb⟩ := mem_intervalBarcode_step_isIso hM hp hiso
    rw [gradePair_def, gradePair_def, ht p.1 ha]; congr 1
    by_cases hlt : p.2.val + 1 < N + 1
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      have hne : ⟨p.2.val + 1, hlt⟩ ≠ i.succ := fun heq ↦ hb <| by
        ext; exact Nat.succ.inj (congrArg Fin.val heq)
      rw [ht _ hne]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
  rw [hmap]

end PersistenceDiagram

/-! ### 4. Whiskering Helpers for Functorial Operations -/

section WhiskerBiproduct

/-- Left whiskering of a natural isomorphism `G ≅ H` along a functor `F`. -/
def whiskerLeftIso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) {G H : D ⥤ E} (e : G ≅ H) : (F ⋙ G) ≅ (F ⋙ H) where
  hom := Functor.whiskerLeft F e.hom
  inv := Functor.whiskerLeft F e.inv
  hom_inv_id := by ext v; simp
  inv_hom_id := by ext v; simp

/-- Left whiskering commutes with finite biproducts of quiver representations. -/
def whiskerLeftBiproductIso {k : Type u} [Field k]
    {Q₁ : Type*} {Q₂ : Type*} [Quiver Q₁] [Quiver Q₂] (F : Paths Q₁ ⥤ Paths Q₂)
    {ι : Type*} [Finite ι] (P : ι → QuiverRep.{u, _, _, t'} k Q₂) :
    (F ⋙ ⨁ P) ≅ ⨁ fun i ↦ (F ⋙ P i) where
  hom := biproduct.lift fun i ↦ Functor.whiskerLeft F (biproduct.π P i)
  inv := biproduct.desc fun i ↦ Functor.whiskerLeft F (biproduct.ι P i)
  hom_inv_id := by
    classical
    cases nonempty_fintype ι; rw [biproduct.lift_desc]
    refine NatTrans.ext (funext fun v ↦ ?_)
    have hsum : (∑ i : ι, Functor.whiskerLeft F (biproduct.π P i) ≫
        Functor.whiskerLeft F (biproduct.ι P i)).app v =
        ∑ i : ι, (biproduct.π P i).app (F.obj v) ≫ (biproduct.ι P i).app (F.obj v) := by simp
    have htot := congrArg (fun η : ⨁ P ⟶ ⨁ P ↦ η.app (F.obj v)) (biproduct.total (f := P))
    simp only [NatTrans.app_sum] at htot; exact hsum.trans htot
  inv_hom_id := by
    classical
    apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc]
    by_cases h : i = j
    · subst h; rw [Category.id_comp, biproduct.ι_π_self]; refine NatTrans.ext (funext fun v ↦ ?_)
      exact congrArg (fun η : P i ⟶ P i ↦ η.app (F.obj v)) (biproduct.ι_π_self P i)
    · rw [Category.id_comp, biproduct.ι_π_ne _ h]; refine NatTrans.ext (funext fun v ↦ ?_)
      exact congrArg (fun η : P i ⟶ P j ↦ η.app (F.obj v)) (biproduct.ι_π_ne P h)

end WhiskerBiproduct

end TypeAPersistence
