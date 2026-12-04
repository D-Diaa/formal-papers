module

public import PaperLib.ModelTheory.OMinimality.CellDecomposition.Defs
public import Mathlib.Data.Finset.Sort

/-!
# Open-Coordinate Projections and Open-Cell Homeomorphisms

The open-coordinate index map `FirstOrder.Language.cellOpenCoords`, coordinate projection
`FirstOrder.Language.cellOpenProj`, openness of `(true, …, true)`-cells, the open-cell
homeomorphism theorem (`FirstOrder.Language.IsTypedOMinimalCell.exists_openCell_homeomorph`), and
ambient definability of the inverse graph.

## Main declarations

- `FirstOrder.Language.cellOpenCoords`, `FirstOrder.Language.cellOpenProj`,
  `FirstOrder.Language.continuous_cellOpenProj`.
- `FirstOrder.Language.IsTypedOMinimalCell.isOpen_of_forall_true`,
  `FirstOrder.Language.IsTypedOMinimalCell.isTypedOMinimalCell_image_cellOpenProj`,
  `FirstOrder.Language.IsTypedOMinimalCell.exists_openCell_homeomorph`,
  `FirstOrder.Language.IsTypedOMinimalCell.definable_graph_symm_of_definableMap`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set Topology

section OpenCellHomeomorph

private lemma continuous_finTail {X : Type*} [TopologicalSpace X] {n : ℕ} :
    Continuous (Fin.tail : (Fin (n + 1) → X) → Fin n → X) :=
  continuous_pi fun i : Fin n ↦ continuous_apply i.succ

private lemma continuousOn_cons_map {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {n : ℕ}
    {s : Set A} {f : A → X} {g : A → Fin n → X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun a : A ↦ (Fin.cons (f a) (g a) : Fin (n + 1) → X)) s :=
  continuousOn_pi.mpr fun i ↦ Fin.cases hf (fun j ↦ (continuous_apply j).comp_continuousOn hg) i

/-- Strictly increasing coordinate map `Fin (cellTypeDim ι) → Fin n` enumerating `{r | ι r}`. -/
def cellOpenCoords {n : ℕ} (ι : Fin n → Bool) : Fin (cellTypeDim ι) → Fin n :=
  fun k ↦ (Finset.univ.filter fun i ↦ ι i).orderEmbOfFin rfl k

/-- Definitional equality for `FirstOrder.Language.cellOpenCoords`. -/
lemma cellOpenCoords_def {n : ℕ} (ι : Fin n → Bool) :
    cellOpenCoords ι = fun k ↦ (Finset.univ.filter fun i ↦ ι i).orderEmbOfFin rfl k := rfl

/-- Coordinate projection `π_ι : (Fin n → M) → (Fin (cellTypeDim ι) → M)` onto `{r | ι r}`. -/
def cellOpenProj {M : Type*} {n : ℕ} (ι : Fin n → Bool) (x : Fin n → M) :
    Fin (cellTypeDim ι) → M :=
  fun k ↦ x (cellOpenCoords ι k)

/-- Definitional equality for `FirstOrder.Language.cellOpenProj`. -/
lemma cellOpenProj_def {M : Type*} {n : ℕ} (ι : Fin n → Bool) (x : Fin n → M) :
    cellOpenProj ι x = fun k ↦ x (cellOpenCoords ι k) := rfl

/-- Coordinate evaluation of `FirstOrder.Language.cellOpenProj`. -/
@[simp, grind =] theorem cellOpenProj_apply {M : Type*} {n : ℕ} (ι : Fin n → Bool) (x : Fin n → M)
    (k : Fin (cellTypeDim ι)) : cellOpenProj ι x k = x (cellOpenCoords ι k) := rfl

/-- The coordinate projection `cellOpenProj ι` is continuous for the product topology. -/
@[fun_prop] theorem continuous_cellOpenProj {M : Type*} [TopologicalSpace M] {n : ℕ}
    (ι : Fin n → Bool) : Continuous (cellOpenProj ι : (Fin n → M) → Fin (cellTypeDim ι) → M) :=
  continuous_pi fun k ↦ continuous_apply (cellOpenCoords ι k)

private lemma cellOpenCoords_strictMono {n : ℕ} (ι : Fin n → Bool) :
    StrictMono (cellOpenCoords ι) := by
  rw [cellOpenCoords_def]; exact ((Finset.univ.filter fun i ↦ ι i).orderEmbOfFin rfl).strictMono

private lemma apply_cellOpenCoords_eq_true {n : ℕ} (ι : Fin n → Bool) (k : Fin (cellTypeDim ι)) :
    ι (cellOpenCoords ι k) = true := by
  rw [cellOpenCoords_def]
  exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ rfl k)).2

private lemma cellOpenCoords_cons_false {n : ℕ} (ι : Fin n → Bool) :
    cellOpenCoords (Fin.cons false ι) =
      fun k ↦ (cellOpenCoords ι (finCongr (cellTypeDim_cons false ι) k)).succ := by
  let s : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun i ↦ (Fin.cons false ι : Fin (n + 1) → Bool) i
  rw [cellOpenCoords_def]; symm
  refine Finset.orderEmbOfFin_unique (s := s) rfl
    (fun k ↦ by simp [s, apply_cellOpenCoords_eq_true])
    (Fin.strictMono_succ.comp ((cellOpenCoords_strictMono ι).comp fun _ _ h ↦ h))

private lemma cellOpenCoords_cons_true {n : ℕ} (ι : Fin n → Bool) :
    cellOpenCoords (Fin.cons true ι) =
      fun k ↦ Fin.cases 0 (fun j ↦ (cellOpenCoords ι j).succ)
        (finCongr (by rw [cellTypeDim_cons]; rfl) k) := by
  let s : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun i ↦ (Fin.cons true ι : Fin (n + 1) → Bool) i
  have hdim : cellTypeDim (Fin.cons true ι) = cellTypeDim ι + 1 := by rw [cellTypeDim_cons]; rfl
  rw [cellOpenCoords_def]; symm
  refine Finset.orderEmbOfFin_unique (s := s) rfl (fun k ↦ ?_) ?_
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases (finCongr hdim k) using Fin.cases with
    | zero => rfl
    | succ j => exact apply_cellOpenCoords_eq_true ι j
  · refine StrictMono.comp (fun a b hab ↦ ?_) (fun _ _ h ↦ h)
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact (lt_irrefl 0 hab).elim
      | succ _ => exact Fin.succ_pos _
    | succ i =>
      cases b using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hab).elim
      | succ _ =>
        exact Fin.succ_lt_succ_iff.mpr (cellOpenCoords_strictMono ι (Fin.succ_lt_succ_iff.mp hab))

private lemma cellOpenProj_cons_false {M : Type*} {n : ℕ} (ι : Fin n → Bool)
    (y : Fin (n + 1) → M) :
    cellOpenProj (Fin.cons false ι) y =
      cellOpenProj ι (Fin.tail y) ∘ finCongr (cellTypeDim_cons false ι) := by
  ext k; simp [cellOpenCoords_cons_false, Fin.tail]

private lemma cellOpenProj_cons_true {M : Type*} {n : ℕ} (ι : Fin n → Bool)
    (y : Fin (n + 1) → M) :
    cellOpenProj (Fin.cons true ι) y =
      Fin.cons (y 0) (cellOpenProj ι (Fin.tail y)) ∘
        finCongr (by rw [cellTypeDim_cons]; rfl) := by
  ext k; rw [cellOpenProj_apply, cellOpenCoords_cons_true, Function.comp_apply]; dsimp only
  generalize finCongr _ k = r; cases r using Fin.cases <;> rfl

section OpenCellTheorems

variable {L : Language} {M : Type*} [LinearOrder M] [TopologicalSpace M] [L.Structure M]

private lemma isOpen_cylinder_lt [OrderTopology M] {n : ℕ} {B : Set (Fin n → M)} (hB : IsOpen B)
    {u v : (Fin (n + 1) → M) → M} (hu : ContinuousOn u (Fin.tail ⁻¹' B))
    (hv : ContinuousOn v (Fin.tail ⁻¹' B)) :
    IsOpen {y : Fin (n + 1) → M | Fin.tail y ∈ B ∧ u y < v y} := by
  have hU : IsOpen (Fin.tail ⁻¹' B : Set (Fin (n + 1) → M)) := hB.preimage continuous_finTail
  have hsub : IsOpen ((Subtype.val : (Fin.tail ⁻¹' B : Set (Fin (n + 1) → M)) → Fin (n + 1) → M) ⁻¹'
      {y | Fin.tail y ∈ B ∧ u y < v y}) := by
    convert isOpen_lt (hu.comp_continuous continuous_subtype_val fun z ↦ z.2)
      (hv.comp_continuous continuous_subtype_val fun z ↦ z.2) using 1
    ext z; exact ⟨fun h ↦ h.2, fun h ↦ ⟨z.2, h⟩⟩
  convert hU.isOpenMap_subtype_val _ hsub using 1
  ext y; simp only [mem_ofPred_eq, mem_image, mem_preimage, Subtype.exists]
  exact ⟨fun ⟨hyB, hlt⟩ ↦ ⟨y, hyB, ⟨hyB, hlt⟩, rfl⟩, fun ⟨_, _, h, rfl⟩ ↦ h⟩

/-- Every `L`-definable `(true, …, true)`-cell `C ⊆ M^n` is open in `M^n` for the order topology. -/
theorem IsTypedOMinimalCell.isOpen_of_forall_true [OrderTopology M] {n : ℕ}
    {ι : Fin n → Bool} {C : Set (Fin n → M)} (hC : L.IsTypedOMinimalCell ι C)
    (hι : ∀ i : Fin n, ι i = true) : IsOpen C := by
  induction hC with
  | zero => exact isOpen_univ
  | sectionCell _ _ _ _ => exact False.elim (by simpa using hι 0)
  | sectorUniv _ _ ih => exact (ih fun i ↦ hι i.succ).preimage continuous_finTail
  | sectorIio _ _ hcont _ ih =>
    exact isOpen_cylinder_lt (ih fun i ↦ hι i.succ) (continuous_apply 0).continuousOn
      (hcont.comp continuous_finTail.continuousOn fun _ h ↦ h)
  | sectorIoi _ _ hcont _ ih =>
    exact isOpen_cylinder_lt (ih fun i ↦ hι i.succ)
      (hcont.comp continuous_finTail.continuousOn fun _ h ↦ h) (continuous_apply 0).continuousOn
  | sectorIoo _ _ _ hcf hcg _ ih =>
    have hB := ih fun i ↦ hι i.succ
    convert (isOpen_cylinder_lt hB (hcf.comp continuous_finTail.continuousOn fun _ h ↦ h)
        (continuous_apply 0).continuousOn).inter
      (isOpen_cylinder_lt hB (continuous_apply 0).continuousOn
        (hcg.comp continuous_finTail.continuousOn fun _ h ↦ h)) using 1
    ext y; simp [and_left_comm, and_assoc]

private lemma isTypedOMinimalCell_finCongr {m m' : ℕ} (h : m = m') {κ : Fin m → Bool}
    {D : Set (Fin m → M)} (hD : L.IsTypedOMinimalCell κ D) :
    L.IsTypedOMinimalCell (κ ∘ finCongr h.symm) ((· ∘ finCongr h.symm) '' D) := by
  subst h; simpa using hD

private lemma isTypedOMinimalCell_univ_of_eq_zero {m : ℕ} (hm : m = 0) (κ : Fin m → Bool) :
    L.IsTypedOMinimalCell κ (Set.univ : Set (Fin m → M)) := by
  subst hm; exact .zero

private lemma cons_true_const_true (d : ℕ) :
    Fin.cons true (fun _ : Fin d ↦ true) = fun _ : Fin (d + 1) ↦ true := by
  ext i; cases i using Fin.cases <;> rfl

private lemma sector_openCell_step {n : ℕ} {ι : Fin n → Bool} {B : Set (Fin n → M)}
    {P : (Fin n → M) → M → Prop} {Φ : (Fin (cellTypeDim ι) → M) → Fin n → M}
    (hΦdef : (Set.univ : Set M).DefinableMap L Φ)
    (hΦcont : ContinuousOn Φ (cellOpenProj ι '' B))
    (hΦleft : ∀ x ∈ B, Φ (cellOpenProj ι x) = x)
    (hcell_d : L.IsTypedOMinimalCell (Fin.cons true (fun _ : Fin (cellTypeDim ι) ↦ true))
      {w : Fin (cellTypeDim ι + 1) → M |
        Fin.tail w ∈ cellOpenProj ι '' B ∧ P (Φ (Fin.tail w)) (w 0)}) :
    let C := {y : Fin (n + 1) → M | Fin.tail y ∈ B ∧ P (Fin.tail y) (y 0)}
    L.IsTypedOMinimalCell (fun _ : Fin (cellTypeDim (Fin.cons true ι)) ↦ true)
        (cellOpenProj (Fin.cons true ι) '' C) ∧
      ∃ Ψ : (Fin (cellTypeDim (Fin.cons true ι)) → M) → Fin (n + 1) → M,
        (Set.univ : Set M).DefinableMap L Ψ ∧
        ContinuousOn Ψ (cellOpenProj (Fin.cons true ι) '' C) ∧
        ∀ y ∈ C, Ψ (cellOpenProj (Fin.cons true ι) y) = y := by
  intro C
  have hdim : cellTypeDim ι + 1 = cellTypeDim (Fin.cons true ι) := (cellTypeDim_cons true ι).symm
  let c : Fin (cellTypeDim (Fin.cons true ι)) ≃ Fin (cellTypeDim ι + 1) := finCongr hdim.symm
  have himg_eq :
      ((· ∘ c) '' {w : Fin (cellTypeDim ι + 1) → M |
        Fin.tail w ∈ cellOpenProj ι '' B ∧ P (Φ (Fin.tail w)) (w 0)}) =
        cellOpenProj (Fin.cons true ι) '' C := by
    ext u; simp only [mem_image, mem_ofPred_eq, C]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨⟨x, hxB, hwx⟩, hPw⟩, rfl⟩
      refine ⟨Fin.cons (w 0) x, ⟨hxB, by rwa [← hwx, hΦleft x hxB] at hPw⟩, ?_⟩
      rw [cellOpenProj_cons_true, Fin.tail_cons, Fin.cons_zero, hwx, Fin.cons_self_tail]
    · rintro ⟨y, ⟨hyB, hPy⟩, rfl⟩
      exact ⟨Fin.cons (y 0) (cellOpenProj ι (Fin.tail y)), ⟨⟨Fin.tail y, hyB, rfl⟩,
        by simpa only [Fin.tail_cons, Fin.cons_zero, hΦleft (Fin.tail y) hyB] using hPy⟩,
        (cellOpenProj_cons_true ι y).symm⟩
  have hcell : L.IsTypedOMinimalCell (fun _ : Fin (cellTypeDim (Fin.cons true ι)) ↦ true)
      (cellOpenProj (Fin.cons true ι) '' C) :=
    himg_eq ▸ isTypedOMinimalCell_finCongr hdim (cons_true_const_true (cellTypeDim ι) ▸ hcell_d)
  let Ψ : (Fin (cellTypeDim (Fin.cons true ι)) → M) → Fin (n + 1) → M :=
    fun u ↦ Fin.cons (u (c.symm 0)) (Φ fun k ↦ u (c.symm k.succ))
  have hΨdef : (Set.univ : Set M).DefinableMap L Ψ := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact Set.DefinableFun.proj L (i := c.symm 0)
    | succ j => exact (hΦdef j).comp fun k ↦ Set.DefinableFun.proj L (i := c.symm k.succ)
  have htail_proj : ∀ y : Fin (n + 1) → M,
      (fun k ↦ cellOpenProj (Fin.cons true ι) y (c.symm k.succ)) =
        cellOpenProj ι (Fin.tail y) := fun y ↦
    funext fun k ↦ by simpa [c] using congr_fun (cellOpenProj_cons_true ι y) (c.symm k.succ)
  have h0_proj : ∀ y : Fin (n + 1) → M, cellOpenProj (Fin.cons true ι) y (c.symm 0) = y 0 :=
    fun y ↦ by simpa [c] using congr_fun (cellOpenProj_cons_true ι y) (c.symm 0)
  have hΨcont : ContinuousOn Ψ (cellOpenProj (Fin.cons true ι) '' C) :=
    continuousOn_cons_map (continuous_apply (c.symm 0)).continuousOn
      (hΦcont.comp (continuous_pi fun k ↦ continuous_apply (c.symm k.succ)).continuousOn
        fun _ ⟨y, hyC, h⟩ ↦ h ▸ ⟨Fin.tail y, hyC.1, (htail_proj y).symm⟩)
  have hΨleft : ∀ y ∈ C, Ψ (cellOpenProj (Fin.cons true ι) y) = y := fun y hyC ↦ by
    change Fin.cons (cellOpenProj (Fin.cons true ι) y (c.symm 0))
      (Φ fun k ↦ cellOpenProj (Fin.cons true ι) y (c.symm k.succ)) = y
    rw [h0_proj y, htail_proj y, hΦleft (Fin.tail y) hyC.1, Fin.cons_self_tail]
  exact ⟨hcell, Ψ, hΨdef, hΨcont, hΨleft⟩

private lemma openCell_homeomorph_aux {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin n → M)}
    (hC : L.IsTypedOMinimalCell ι C) :
    L.IsTypedOMinimalCell (fun _ : Fin (cellTypeDim ι) ↦ true) (cellOpenProj ι '' C) ∧
      ∃ Φ : (Fin (cellTypeDim ι) → M) → Fin n → M,
        (Set.univ : Set M).DefinableMap L Φ ∧
        ContinuousOn Φ (cellOpenProj ι '' C) ∧
        ∀ x ∈ C, Φ (cellOpenProj ι x) = x := by
  induction hC with
  | @zero κ =>
    have h0 : cellTypeDim κ = 0 := cellTypeDim_zero κ
    have heq : cellOpenProj κ '' (Set.univ : Set (Fin 0 → M)) = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ ⟨Fin.elim0, trivial, funext fun k ↦ Fin.elim0 (finCongr h0 k)⟩
    exact ⟨by rw [heq]; exact isTypedOMinimalCell_univ_of_eq_zero h0 _,
      fun _ ↦ Fin.elim0, fun i ↦ Fin.elim0 i, continuous_const.continuousOn,
      fun _ _ ↦ Subsingleton.elim _ _⟩
  | @sectionCell m κ B f _ hf hcont ih =>
    rcases ih with ⟨hBopen, Φ, hΦdef, hΦcont, hΦleft⟩
    have hdim : cellTypeDim κ = cellTypeDim (Fin.cons false κ) := (cellTypeDim_cons false κ).symm
    let c : Fin (cellTypeDim (Fin.cons false κ)) ≃ Fin (cellTypeDim κ) := finCongr hdim.symm
    have hcomp_eq : ∀ y : Fin (m + 1) → M,
        cellOpenProj (Fin.cons false κ) y ∘ c.symm = cellOpenProj κ (Fin.tail y) := fun y ↦
      funext fun k ↦ by simpa [c] using congr_fun (cellOpenProj_cons_false κ y) (c.symm k)
    have himg_eq : ((· ∘ c) '' (cellOpenProj κ '' B)) =
        cellOpenProj (Fin.cons false κ) '' {y | Fin.tail y ∈ B ∧ y 0 = f (Fin.tail y)} := by
      ext u; simp only [mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨v, ⟨x, hxB, hvx⟩, hvu⟩ ↦ ⟨Fin.cons (f x) x, ⟨hxB, rfl⟩,
          by rw [cellOpenProj_cons_false, Fin.tail_cons, hvx]; exact hvu⟩,
        fun ⟨y, ⟨hyB, _⟩, hyu⟩ ↦ ⟨cellOpenProj κ (Fin.tail y), ⟨Fin.tail y, hyB, rfl⟩,
          (cellOpenProj_cons_false κ y).symm.trans hyu⟩⟩
    refine ⟨himg_eq ▸ isTypedOMinimalCell_finCongr hdim hBopen,
      fun u ↦ Fin.cons (f (Φ (u ∘ c.symm))) (Φ (u ∘ c.symm)), ?_, ?_, ?_⟩
    · have hΦ' : (Set.univ : Set M).DefinableMap L (fun u ↦ Φ (u ∘ c.symm)) :=
        fun j ↦ (hΦdef j).comp fun k ↦ Set.DefinableFun.proj L (i := c.symm k)
      intro i; cases i using Fin.cases with
      | zero => exact hf.comp hΦ'
      | succ j => exact hΦ' j
    · have hbase : ContinuousOn (fun u ↦ Φ (u ∘ c.symm))
          (cellOpenProj (Fin.cons false κ) '' {y | Fin.tail y ∈ B ∧ y 0 = f (Fin.tail y)}) :=
        hΦcont.comp (continuous_pi fun k ↦ continuous_apply (c.symm k)).continuousOn
          fun _ ⟨y, hy, h⟩ ↦ h ▸ ⟨Fin.tail y, hy.1, (hcomp_eq y).symm⟩
      have hmaps : MapsTo (fun u ↦ Φ (u ∘ c.symm))
          (cellOpenProj (Fin.cons false κ) '' {y | Fin.tail y ∈ B ∧ y 0 = f (Fin.tail y)}) B := by
        rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [hcomp_eq y, hΦleft (Fin.tail y) hy.1]; exact hy.1
      exact continuousOn_cons_map (hcont.comp hbase hmaps) hbase
    · intro y hy; dsimp only; rw [hcomp_eq y, hΦleft (Fin.tail y) hy.1, ← hy.2, Fin.cons_self_tail]
  | @sectorUniv m κ B _ hne ih =>
    rcases ih with ⟨hBopen, Φ, hΦdef, hΦcont, hΦleft⟩
    simpa using sector_openCell_step (P := fun _ _ ↦ True) hΦdef hΦcont hΦleft
      (by simpa using IsTypedOMinimalCell.sectorUniv hBopen hne)
  | @sectorIio m κ B g _ hg hcont hfib ih =>
    rcases ih with ⟨hBopen, Φ, hΦdef, hΦcont, hΦleft⟩
    have hmaps : MapsTo Φ (cellOpenProj κ '' B) B := by rintro _ ⟨x, hx, rfl⟩; rwa [hΦleft x hx]
    exact sector_openCell_step (P := fun x t ↦ t < g x) hΦdef hΦcont hΦleft
      (.sectorIio hBopen (hg.comp hΦdef) (hcont.comp hΦcont hmaps) fun u hu ↦ hfib _ (hmaps hu))
  | @sectorIoi m κ B f _ hf hcont hfib ih =>
    rcases ih with ⟨hBopen, Φ, hΦdef, hΦcont, hΦleft⟩
    have hmaps : MapsTo Φ (cellOpenProj κ '' B) B := by rintro _ ⟨x, hx, rfl⟩; rwa [hΦleft x hx]
    exact sector_openCell_step (P := fun x t ↦ f x < t) hΦdef hΦcont hΦleft
      (.sectorIoi hBopen (hf.comp hΦdef) (hcont.comp hΦcont hmaps) fun u hu ↦ hfib _ (hmaps hu))
  | @sectorIoo m κ B f g _ hf hg hcf hcg hfib ih =>
    rcases ih with ⟨hBopen, Φ, hΦdef, hΦcont, hΦleft⟩
    have hmaps : MapsTo Φ (cellOpenProj κ '' B) B := by rintro _ ⟨x, hx, rfl⟩; rwa [hΦleft x hx]
    exact sector_openCell_step (P := fun x t ↦ f x < t ∧ t < g x) hΦdef hΦcont hΦleft
      (.sectorIoo hBopen (hf.comp hΦdef) (hg.comp hΦdef) (hcf.comp hΦcont hmaps)
        (hcg.comp hΦcont hmaps) fun u hu ↦ hfib _ (hmaps hu))

/-- The open-coordinate projection `cellOpenProj ι '' C` of any `L`-definable `ι`-cell `C ⊆ M^n`
is an `L`-definable `(true, …, true)`-cell in `M^(cellTypeDim ι)`. -/
theorem IsTypedOMinimalCell.isTypedOMinimalCell_image_cellOpenProj
    {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin n → M)} (hC : L.IsTypedOMinimalCell ι C) :
    L.IsTypedOMinimalCell (fun _ : Fin (cellTypeDim ι) ↦ true) (cellOpenProj ι '' C) :=
  (openCell_homeomorph_aux hC).1

/-- **Open-cell homeomorphism.** For every `L`-definable `ι`-cell `C ⊆ M^n`, `cellOpenProj ι '' C`
is an open `(true, …, true)`-cell in `M^(cellTypeDim ι)` and `cellOpenProj ι` restricts to a
homeomorphism `e : C ≃ₜ (cellOpenProj ι '' C)` whose inverse agrees with an `M`-definable
continuous map `Φ`. -/
theorem IsTypedOMinimalCell.exists_openCell_homeomorph [OrderTopology M]
    {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin n → M)} (hC : L.IsTypedOMinimalCell ι C) :
    L.IsTypedOMinimalCell (fun _ : Fin (cellTypeDim ι) ↦ true) (cellOpenProj ι '' C) ∧
      IsOpen (cellOpenProj ι '' C) ∧
      ∃ (e : C ≃ₜ (cellOpenProj ι '' C)) (Φ : (Fin (cellTypeDim ι) → M) → Fin n → M),
        (∀ x : C, (e x : Fin (cellTypeDim ι) → M) = cellOpenProj ι x.1) ∧
        (Set.univ : Set M).DefinableMap L Φ ∧
        ContinuousOn Φ (cellOpenProj ι '' C) ∧
        ∀ u : cellOpenProj ι '' C, (e.symm u : Fin n → M) = Φ u.1 := by
  rcases openCell_homeomorph_aux hC with ⟨hopen_cell, Φ, hΦdef, hΦcont, hΦleft⟩
  have hmaps : ∀ u : cellOpenProj ι '' C, Φ u.1 ∈ C := fun u ↦ by
    rcases u.2 with ⟨x, hxC, hxu⟩; rw [← hxu, hΦleft x hxC]; exact hxC
  let e : C ≃ₜ (cellOpenProj ι '' C) :=
    { toFun := fun x ↦ ⟨cellOpenProj ι x.1, Set.mem_image_of_mem _ x.2⟩
      invFun := fun u ↦ ⟨Φ u.1, hmaps u⟩
      left_inv := fun x ↦ Subtype.ext (hΦleft x.1 x.2)
      right_inv := fun u ↦ Subtype.ext <| by
        rcases u.2 with ⟨x, hxC, hxu⟩
        change cellOpenProj ι (Φ u.1) = u.1; rw [← hxu, hΦleft x hxC]
      continuous_toFun :=
        ((continuous_cellOpenProj ι).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (hΦcont.comp_continuous continuous_subtype_val fun u ↦ u.2).subtype_mk _ }
  exact ⟨hopen_cell, hopen_cell.isOpen_of_forall_true fun _ ↦ rfl, e, Φ,
    fun _ ↦ rfl, hΦdef, hΦcont, fun _ ↦ rfl⟩

/-- If `e.symm` agrees on `cellOpenProj ι '' C` with an `M`-definable map `Φ`, then the ambient
graph of `e.symm` in `M^(cellTypeDim ι) × M^n` is definable over `M`. -/
theorem IsTypedOMinimalCell.definable_graph_symm_of_definableMap [L.IsOrdered]
    [L.OrderedStructure M] {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin n → M)}
    (hC : L.IsTypedOMinimalCell ι C) (e : C ≃ₜ (cellOpenProj ι '' C))
    {Φ : (Fin (cellTypeDim ι) → M) → Fin n → M}
    (hΦ : (Set.univ : Set M).DefinableMap L Φ)
    (hsymm : ∀ u : cellOpenProj ι '' C, (e.symm u : Fin n → M) = Φ u.1) :
    (Set.univ : Set M).Definable L
      {w : Fin (cellTypeDim ι) ⊕ Fin n → M |
        ∃ hu : w ∘ Sum.inl ∈ cellOpenProj ι '' C,
          (e.symm ⟨w ∘ Sum.inl, hu⟩ : Fin n → M) = w ∘ Sum.inr} := by
  have hdom : (Set.univ : Set M).Definable L
      {w : Fin (cellTypeDim ι) ⊕ Fin n → M | w ∘ Sum.inl ∈ cellOpenProj ι '' C} :=
    (hC.isTypedOMinimalCell_image_cellOpenProj.definable).preimage_comp Sum.inl
  have heq_coords : (Set.univ : Set M).Definable L
      {w : Fin (cellTypeDim ι) ⊕ Fin n → M | ∀ i : Fin n, Φ (w ∘ Sum.inl) i = w (Sum.inr i)} := by
    rw [Set.ofPred_forall]
    refine Set.definable_iInter_of_finite fun i ↦ ?_
    exact ((hΦ i).comp fun k ↦ Set.DefinableFun.proj L (i := Sum.inl k)).ofPred_eq
      (Set.DefinableFun.proj L (i := Sum.inr i))
  convert hdom.inter heq_coords using 1
  ext w; simp only [mem_ofPred_eq, mem_inter_iff]
  refine ⟨fun ⟨hu, hw⟩ ↦ ⟨hu, fun i ↦ ?_⟩, fun ⟨hu, hw⟩ ↦ ⟨hu, funext fun i ↦ ?_⟩⟩
  · have hi := congr_fun hw i; rwa [hsymm ⟨w ∘ Sum.inl, hu⟩] at hi
  · rw [hsymm ⟨w ∘ Sum.inl, hu⟩]; exact hw i

end OpenCellTheorems

end OpenCellHomeomorph

end FirstOrder.Language
