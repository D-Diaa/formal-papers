module

public import PaperLib.GroupTheory.SmallCancellation.FreeProductPeel

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Exterior Boundary Reduction and Exact Free-Product Diagrams

Implements exterior backtrack folding and single-factor consolidation on
`Monoid.CoprodI.FreeProdDiagram`, yielding exact reduced boundary diagrams for every non-identity
element of `Subgroup.normalClosure R`.

## Main declarations

* `Monoid.CoprodI.exists_fold_exterior_backtrack_fp`: deletes a consecutive cancelling pair from
  the exterior boundary of a `FreeProdDiagram R`.
* `Monoid.CoprodI.exists_step_reduce_exterior_exact`: strictly shortens any non-reduced exterior
  boundary while preserving `evalLetters` and `numRFaces`.
* `Monoid.CoprodI.exists_exact_freeProdDiagram_of_isProdConj`: produces a `FreeProdDiagram R`
  with exact boundary word `wordToLetters (toWord w)` and `numRFaces ≤ m`.
-/

@[expose] public section

namespace Monoid.CoprodI

open Group

section BoundaryReduce

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- An injection from a finite type into another that misses a point gives strict cardinality `<`.
-/
private lemma card_lt_of_inj_not_surj_fp {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (b : β) (hb : ∀ a, f a ≠ b) :
    Fintype.card α < Fintype.card β := by
  classical
  have himg : (Finset.univ.image f).card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  have hsub : Finset.univ.image f ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    rcases Finset.mem_image.mp (heq.symm ▸ Finset.mem_univ b) with ⟨a, _, ha⟩
    exact hb a ha
  rw [← himg]; exact Finset.card_lt_card hsub

/-- If `q` embeds via injective `f` into `p` and agrees with `p` along the orbit of `d₀`, then
`cycleLen q b₀ = cycleLen p d₀` and powers match. -/
private lemma same_orbit_of_agree_fp {α β : Type*} [Finite α] [Finite β]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (f : β → α) (hf : Function.Injective f)
    (d₀ : α) (b₀ : β) (hb₀ : f b₀ = d₀)
    (hstep : ∀ k : ℕ, f ((q ^ k) b₀) = (p ^ k) d₀ → f (q ((q ^ k) b₀)) = p (f ((q ^ k) b₀))) :
    (∀ k : ℕ, f ((q ^ k) b₀) = (p ^ k) d₀) ∧ cycleLen q b₀ = cycleLen p d₀ := by
  have hpow : ∀ k : ℕ, f ((q ^ k) b₀) = (p ^ k) d₀ := fun k ↦ by
    induction k with
    | zero => exact hb₀
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep k ih, ih, pow_succ']; rfl
  refine ⟨hpow, le_antisymm ?_ ?_⟩
  · by_contra hlt
    exact cycleLen_minimal q b₀ (cycleLen_pos p d₀) (by omega)
      (hf (by rw [hpow, hb₀, pow_cycleLen]))
  · by_contra hlt
    exact cycleLen_minimal p d₀ (cycleLen_pos q b₀) (by omega)
      (by rw [← hpow, pow_cycleLen, hb₀])

/-- Transport `face_spec` and bound `numRFaces` along a face-preserving map `toOld : M'.Dart →
D.M.Dart` that agrees with `D.M.φ` and `D.lbl` on all interior faces. -/
private lemma lift_diagram_of_toOld {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    (M' : CombMap) (hiso' : IsEmpty M'.Iso) (hconn' : M'.numComps = 1) (hpl' : M'.eulerChar = 2)
    (dStart' : M'.Dart) (lbl' : M'.Dart → Letter H)
    (lbl'_α : ∀ x, lbl' (M'.α x) = invLetter (lbl' x))
    (toOld : M'.Dart → D.M.Dart) (htoOld_inj : Function.Injective toOld)
    (hstep_int : ∀ x : M'.Dart, faceOf M' x ≠ faceOf M' dStart' →
      toOld (M'.φ x) = D.M.φ (toOld x) ∧ lbl' x = D.lbl (toOld x))
    (hsc : ∀ x y : M'.Dart, faceOf M' x ≠ faceOf M' dStart' → faceOf M' y ≠ faceOf M' dStart' →
      (M'.φ.SameCycle x y ↔ D.M.φ.SameCycle (toOld x) (toOld y)))
    (hne_ext : ∀ x : M'.Dart, faceOf M' x ≠ faceOf M' dStart' → faceOf D.M (toOld x) ≠ D.fExt) :
    ∃ D' : FreeProdDiagram R, Fintype.card D'.M.Dart = Fintype.card M'.Dart ∧
      D'.boundaryWord = rawFaceWord M' lbl' dStart' ∧ D'.numRFaces ≤ D.numRFaces := by
  classical
  have hfw_int : ∀ x : M'.Dart, faceOf M' x ≠ faceOf M' dStart' →
      rawFaceWord M' lbl' x = D.faceWord (toOld x) := fun x hx ↦ by
    have horb := same_orbit_of_agree_fp D.M.φ M'.φ toOld htoOld_inj (toOld x) x rfl fun k _ ↦
      (hstep_int _ (by rw [faceOf_pow_φ]; exact hx)).1
    change rawFaceWord M' lbl' x = rawFaceWord D.M D.lbl (toOld x)
    exact List.ext_getElem (by simp [horb.2]) fun i hi _ ↦ by
      rw [rawFaceWord_getElem, rawFaceWord_getElem,
        (hstep_int _ (by rw [faceOf_pow_φ]; exact hx)).2, horb.1 i]
  let D' : FreeProdDiagram R :=
    { M := M', hiso := hiso', hconn := hconn', hpl := hpl'
      fExt := faceOf M' dStart', dStart := dStart', dStart_mem := rfl
      lbl := lbl', lbl_α := lbl'_α
      face_spec := fun f hf ↦ by
        obtain ⟨x, hx⟩ := Quotient.exists_rep f; change faceOf M' x = f at hx
        have hx_ne : faceOf M' x ≠ faceOf M' dStart' := hx.symm ▸ hf
        rcases D.face_spec (faceOf D.M (toOld x)) (hne_ext x hx_ne) with
          ⟨d, hd, r, hr, hsub⟩ | ⟨d, hd, hfac⟩
        · rcases (sameCycle_iff_exists_nat_pow D.M.φ (toOld x) d).mp
            ((faceOf_eq_iff D.M _ _).mp hd.symm) with ⟨k, hk⟩
          have horb := same_orbit_of_agree_fp D.M.φ M'.φ toOld htoOld_inj (toOld x) x rfl
            fun j _ ↦ (hstep_int _ (by rw [faceOf_pow_φ]; exact hx_ne)).1
          let y := (M'.φ ^ k) x
          have hy_old : toOld y = d := (horb.1 k).trans hk
          have hy_f : faceOf M' y = f := (faceOf_pow_φ M' k x).trans hx
          exact Or.inl ⟨y, hy_f, r, hr, (hfw_int y (hy_f.symm ▸ hf)).symm ▸ hy_old.symm ▸ hsub⟩
        · rcases (sameCycle_iff_exists_nat_pow D.M.φ (toOld x) d).mp
            ((faceOf_eq_iff D.M _ _).mp hd.symm) with ⟨k, hk⟩
          have horb := same_orbit_of_agree_fp D.M.φ M'.φ toOld htoOld_inj (toOld x) x rfl
            fun j _ ↦ (hstep_int _ (by rw [faceOf_pow_φ]; exact hx_ne)).1
          let y := (M'.φ ^ k) x
          have hy_old : toOld y = d := (horb.1 k).trans hk
          have hy_f : faceOf M' y = f := (faceOf_pow_φ M' k x).trans hx
          exact Or.inr ⟨y, hy_f, (hfw_int y (hy_f.symm ▸ hf)).symm ▸ hy_old.symm ▸ hfac⟩ }
  let S' := Finset.univ.filter fun f : Quotient (orbitSetoid M'.φ) ↦ D'.IsRFace f
  let S := Finset.univ.filter fun f : Quotient (orbitSetoid D.M.φ) ↦ D.IsRFace f
  let proj : Quotient (orbitSetoid M'.φ) → Quotient (orbitSetoid D.M.φ) :=
    Quotient.lift (fun x ↦ if faceOf M' x = D'.fExt then D.fExt else faceOf D.M (toOld x))
      fun x y hxy ↦ by
        have hfeq : faceOf M' x = faceOf M' y := Quotient.sound hxy
        by_cases hx : faceOf M' x = D'.fExt
        · have hy : faceOf M' y = D'.fExt := hfeq.symm.trans hx
          simp [hx, hy]
        · have hy : faceOf M' y ≠ D'.fExt := hfeq ▸ hx
          simp only [hx, hy, ↓reduceIte]
          exact Quotient.sound ((hsc x y hx hy).mp hxy)
  have hproj_inj : Set.InjOn proj S' := fun f₁ hf₁ f₂ hf₂ heq ↦ by
    have h1 : f₁ ≠ D'.fExt := (Finset.mem_filter.mp hf₁).2.1
    have h2 : f₂ ≠ D'.fExt := (Finset.mem_filter.mp hf₂).2.1
    refine Quotient.inductionOn₂ f₁ f₂ (fun x y hx hy hxy ↦ ?_) h1 h2 heq
    change (if faceOf M' x = D'.fExt then D.fExt else faceOf D.M (toOld x)) =
      (if faceOf M' y = D'.fExt then D.fExt else faceOf D.M (toOld y)) at hxy
    have hx' : faceOf M' x ≠ D'.fExt := hx
    have hy' : faceOf M' y ≠ D'.fExt := hy
    simp only [hx', hy', ↓reduceIte] at hxy
    exact Quotient.sound ((hsc x y hx' hy').mpr ((faceOf_eq_iff D.M _ _).mp hxy))
  have himg : S'.image proj ⊆ S := fun g hg ↦ by
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    have hrf : D'.IsRFace f := (Finset.mem_filter.mp hf).2
    rcases hrf.2 with ⟨x, hx, r, hr, hsub_r⟩
    have hx_ne : faceOf M' x ≠ D'.fExt := hx.symm ▸ hrf.1
    have hp : proj f = faceOf D.M (toOld x) := by
      rw [← hx]; change (if faceOf M' x = D'.fExt then D.fExt else faceOf D.M (toOld x)) = _
      simp [hx_ne]
    rw [hp, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hne_ext x hx_ne, toOld x, rfl, r, hr, ?_⟩
    exact (hfw_int x hx_ne) ▸ hsub_r
  have hnum : D'.numRFaces ≤ D.numRFaces := by
    calc D'.numRFaces = S'.card := rfl
      _ = (S'.image proj).card := (Finset.card_image_of_injOn hproj_inj).symm
      _ ≤ S.card := Finset.card_le_card himg
      _ = D.numRFaces := rfl
  exact ⟨D', rfl, rfl, hnum⟩

/-- Orbit and step formulas for `M.swapSigma d (M.φ (M.φ d))`, splitting `{d, M.φ d}` into
a 2-gon and short-circuiting the remainder of `faceOf M d`. -/
private lemma swapBacktrack_core_fp (M : CombMap) (d : M.Dart) (hdd' : M.φ d ≠ d)
    (h2 : M.φ (M.φ d) ≠ d) :
    (M.swapSigma d (M.φ (M.φ d))).φ d = M.φ d ∧
      (M.swapSigma d (M.φ (M.φ d))).φ (M.φ d) = d ∧
      (∀ x : M.Dart, x ≠ d → x ≠ M.φ d →
        (M.swapSigma d (M.φ (M.φ d))).φ x = if M.φ x = d then M.φ (M.φ d) else M.φ x) ∧
      (∀ x : M.Dart, x ≠ d → x ≠ M.φ d →
        ¬ (M.swapSigma d (M.φ (M.φ d))).φ.SameCycle d x) ∧
      (∀ x y : M.Dart, x ≠ d → x ≠ M.φ d → y ≠ d → y ≠ M.φ d →
        ((M.swapSigma d (M.φ (M.φ d))).φ.SameCycle x y ↔ M.φ.SameCycle x y)) := by
  classical
  let ψ : Equiv.Perm M.Dart := Equiv.swap d (M.φ (M.φ d)) * M.φ
  have hφ : (M.swapSigma d (M.φ (M.φ d))).φ = ψ := M.swapSigma_φ d (M.φ (M.φ d))
  have hne_d'φ : M.φ d ≠ M.φ (M.φ d) := fun h ↦ hdd' (M.φ.injective h.symm)
  have h1 : ψ d = M.φ d := by
    simp only [ψ, Equiv.Perm.mul_apply]; exact Equiv.swap_apply_of_ne_of_ne hdd' hne_d'φ
  have h1' : ψ (M.φ d) = d := by simp only [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hstep : ∀ x : M.Dart, x ≠ d → x ≠ M.φ d →
      ψ x = if M.φ x = d then M.φ (M.φ d) else M.φ x := fun x _ hxd' ↦ by
    simp only [ψ, Equiv.Perm.mul_apply]
    by_cases h : M.φ x = d
    · simp only [h, Equiv.swap_apply_left, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne h (fun heq ↦ hxd' (M.φ.injective heq))
  have hnot : ∀ x : M.Dart, x ≠ d → x ≠ M.φ d → ¬ ψ.SameCycle d x := fun x hxd hxd' hsc ↦ by
    rcases (sameCycle_iff_exists_nat_pow ψ d x).mp hsc with ⟨k, rfl⟩
    have hmem : ∀ n : ℕ, (ψ ^ n) d = d ∨ (ψ ^ n) d = M.φ d := fun n ↦ by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h] <;> [exact Or.inr h1; exact Or.inl h1']
    rcases hmem k with h | h <;> [exact hxd h; exact hxd' h]
  let p₁ := puncturePerm M.φ d
  let d'sub : {z : M.Dart // z ≠ d} := ⟨M.φ d, hdd'⟩
  let p₂ := puncturePerm p₁ d'sub
  have hp2 : ∀ u : {z : {w : M.Dart // w ≠ d} // z ≠ d'sub},
      ψ u.1.1 = (p₂ u).1.1 := fun u ↦ by
    rw [hstep u.1.1 u.1.2 (fun h ↦ u.2 (Subtype.ext h)), puncturePerm_val_apply]
    have hp1_d' : (p₁ d'sub).1 = M.φ (M.φ d) := by
      rw [puncturePerm_val_apply]; simp only [d'sub, h2, ↓reduceIte]
    by_cases h : M.φ u.1.1 = d
    · have hpeq : p₁ u.1 = d'sub :=
        Subtype.ext (by rw [puncturePerm_val_apply]; simp only [h, ↓reduceIte]; rfl)
      simp only [h, hpeq, ↓reduceIte, hp1_d']
    · have hpne : p₁ u.1 ≠ d'sub := fun heq ↦ u.1.2 (M.φ.injective (by
        have hv := congrArg Subtype.val heq; rw [puncturePerm_val_apply] at hv
        simp only [h, ↓reduceIte] at hv; exact hv))
      simp only [h, hpne, ↓reduceIte]; rw [puncturePerm_val_apply]; simp only [h, ↓reduceIte]
  have hpow : ∀ (k : ℕ) (u : {z : {w : M.Dart // w ≠ d} // z ≠ d'sub}),
      (ψ ^ k) u.1.1 = ((p₂ ^ k) u).1.1 := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro u; rw [pow_succ', Equiv.Perm.mul_apply, ih, hp2, pow_succ', Equiv.Perm.mul_apply]
  have hsc : ∀ x y : M.Dart, x ≠ d → x ≠ M.φ d → y ≠ d → y ≠ M.φ d →
      (ψ.SameCycle x y ↔ M.φ.SameCycle x y) := fun x y hx1 hx2 hy1 hy2 ↦ by
    let ux : {z : {w : M.Dart // w ≠ d} // z ≠ d'sub} :=
      ⟨⟨x, hx1⟩, fun h ↦ hx2 (congrArg Subtype.val h)⟩
    let uy : {z : {w : M.Dart // w ≠ d} // z ≠ d'sub} :=
      ⟨⟨y, hy1⟩, fun h ↦ hy2 (congrArg Subtype.val h)⟩
    have hiff : ψ.SameCycle x y ↔ p₂.SameCycle ux uy := by
      rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]; constructor
      · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext (Subtype.ext ((hpow k ux).symm.trans hk))⟩
      · rintro ⟨k, hk⟩; exact ⟨k, (hpow k ux).trans (congrArg (fun z ↦ z.1.1) hk)⟩
    rw [hiff, sameCycle_puncturePerm_iff, sameCycle_puncturePerm_iff]
  rw [hφ]; exact ⟨h1, h1', hstep, hnot, hsc⟩

/-- Planar invariants of `M.swapSigma d (M.φ (M.φ d))` when `d` and `M.φ (M.φ d)` lie in
distinct vertices. -/
private lemma swapBacktrack_connected_fp (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (hpl : M.eulerChar = 2)
    (d : M.Dart) (h2 : M.φ (M.φ d) ≠ d) (hnotσ : ¬ M.σ.SameCycle d (M.φ (M.φ d))) :
    IsEmpty (M.swapSigma d (M.φ (M.φ d))).Iso ∧
      (M.swapSigma d (M.φ (M.φ d))).numComps = 1 ∧
      (M.swapSigma d (M.φ (M.φ d))).eulerChar = 2 := by
  have hscφ : M.φ.SameCycle d (M.φ (M.φ d)) :=
    (sameCycle_iff_exists_nat_pow M.φ d (M.φ (M.φ d))).mpr
      ⟨2, by simp [pow_succ', Equiv.Perm.mul_apply]⟩
  have hV := M.swapSigma_numVerts_of_not_sameCycle hnotσ
  have hE := M.swapSigma_numEdges d (M.φ (M.φ d))
  have hF := M.swapSigma_numFaces_of_sameCycle hscφ (Ne.symm h2)
  have hV1 : 1 ≤ M.numVerts := by
    have hpos : 0 < Nat.card (Quotient (orbitSetoid M.σ)) :=
      Nat.card_pos_iff.mpr ⟨⟨Quotient.mk (orbitSetoid M.σ) d⟩, inferInstance⟩
    change 1 ≤ numCycles M.σ + Fintype.card M.Iso
    rw [numCycles_def]; omega
  have hχ : (M.swapSigma d (M.φ (M.φ d))).eulerChar = 2 := by
    have h1 : (M.swapSigma d (M.φ (M.φ d))).eulerChar =
        ((M.swapSigma d (M.φ (M.φ d))).numVerts : ℤ) -
        ((M.swapSigma d (M.φ (M.φ d))).numEdges : ℤ) +
        ((M.swapSigma d (M.φ (M.φ d))).numFaces : ℤ) := rfl
    have h2' : M.eulerChar = (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) := rfl
    omega
  have hall : ∀ x y : (M.swapSigma d (M.φ (M.φ d))).Dart,
      (M.swapSigma d (M.φ (M.φ d))).compSetoid.r x y := fun x y ↦
    M.swapSigma_comp_of_not_sameCycle hnotσ x y (compSetoid_all M hiso hconn x y)
  have hsub : Subsingleton (Quotient (M.swapSigma d (M.φ (M.φ d))).compSetoid) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound (hall x y)⟩
  have hle1 : Nat.card (Quotient (M.swapSigma d (M.φ (M.φ d))).compSetoid) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr hsub
  have hpos1 : 0 < Nat.card (Quotient (M.swapSigma d (M.φ (M.φ d))).compSetoid) :=
    Nat.card_pos_iff.mpr
      ⟨⟨Quotient.mk (M.swapSigma d (M.φ (M.φ d))).compSetoid d⟩, inferInstance⟩
  have hi0 : Fintype.card (M.swapSigma d (M.φ (M.φ d))).Iso = 0 := @Fintype.card_eq_zero _ _ hiso
  have hconn₁ : (M.swapSigma d (M.φ (M.φ d))).numComps = 1 := by
    change Nat.card (Quotient (M.swapSigma d (M.φ (M.φ d))).compSetoid) +
      Fintype.card (M.swapSigma d (M.φ (M.φ d))).Iso = 1
    omega
  exact ⟨hiso, hconn₁, hχ⟩

/-- Collapse a 2-gon `{d, d'}` (`d' ≠ M₁.α d`, `lbl d' = invLetter (lbl d)`) in a planar map `M₁`
obtained from `D` by deleting `d`. -/
private lemma collapseBigon_fp (M₁ : CombMap) (hiso₁ : IsEmpty M₁.Iso)
    (hconn₁ : M₁.numComps = 1) (hpl₁ : M₁.eulerChar = 2)
    (d d' : M₁.Dart) (hφd : M₁.φ d = d') (hφd' : M₁.φ d' = d)
    (hdd' : d' ≠ d) (hα : d' ≠ M₁.α d) (bVal : M₁.Dart) (hb_ne : bVal ≠ d ∧ bVal ≠ d')
    (lbl : M₁.Dart → Letter H) (lbl_α : ∀ x, lbl (M₁.α x) = invLetter (lbl x))
    (hbt : lbl d' = invLetter (lbl d)) :
    let M₂ := M₁.deleteEdge d
    ∃ (toM₁ : M₂.Dart → M₁.Dart) (dStart₂ : M₂.Dart),
      IsEmpty M₂.Iso ∧ M₂.numComps = 1 ∧ M₂.eulerChar = 2 ∧
      Fintype.card M₂.Dart + 2 = Fintype.card M₁.Dart ∧
      Function.Injective toM₁ ∧
      (∀ x : M₂.Dart, toM₁ x ≠ d ∧ toM₁ x ≠ d') ∧
      (∀ x : M₂.Dart, toM₁ (M₂.φ x) = M₁.φ (toM₁ x)) ∧
      (∀ x y : M₂.Dart, M₂.φ.SameCycle x y ↔ M₁.φ.SameCycle (toM₁ x) (toM₁ y)) ∧
      (∀ x : M₂.Dart, lbl x.1.1 = lbl (toM₁ x)) ∧
      toM₁ dStart₂ = bVal ∧
      rawFaceWord M₂ (fun x ↦ lbl x.1.1) dStart₂ = rawFaceWord M₁ lbl bVal := by
  classical
  have hbigon : ∀ x : M₁.Dart, M₁.φ.SameCycle d x ↔ x = d ∨ x = d' := fun x ↦ by
    rw [sameCycle_iff_exists_nat_pow]; constructor
    · rintro ⟨k, rfl⟩; induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h] <;> [exact Or.inr hφd; exact Or.inl hφd']
    · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, by rw [pow_one]; exact hφd⟩]
  have hdiff : ¬ M₁.φ.SameCycle d (M₁.α d) := by
    rw [hbigon]; rintro (h | h)
    · exact M₁.α_no_fix d h
    · exact hα h.symm
  set M₂ := M₁.deleteEdge d
  have hdel := M₁.planar_deleteEdge_diffFace d (by rw [hpl₁, hconn₁]; norm_num) hdiff
  have hiso₂ : IsEmpty M₂.Iso := deleteEdge_isEmpty_iso M₁ d hiso₁
    (fun h ↦ hdiff ((sameCycle_iff_exists_nat_pow M₁.φ (M₁.α d) d).mpr
      ⟨1, by rw [pow_one, CombMap.φ_apply, M₁.α_involution, h]⟩).symm)
    (fun h ↦ hα (hφd.symm.trans (by rw [CombMap.φ_apply, h])))
    (fun ⟨h, _⟩ ↦ hdd' (hφd.symm.trans (by rw [CombMap.φ_apply, h])))
  let toM₁ : M₂.Dart → M₁.Dart := fun x ↦ if x.1.1 = d' then M₁.α d else x.1.1
  have htoM₁_ne : ∀ x : M₂.Dart, toM₁ x ≠ d ∧ toM₁ x ≠ d' := fun x ↦ by
    dsimp only [toM₁]; split_ifs with h
    · exact ⟨M₁.α_no_fix d, hα.symm⟩
    · exact ⟨x.1.2, h⟩
  have htoM₁_inj : Function.Injective toM₁ := fun x y hxy ↦ by
    dsimp only [toM₁] at hxy; split_ifs at hxy with hx hy hy
    · exact Subtype.ext (Subtype.ext (hx.trans hy.symm))
    · exact False.elim (y.2 hxy.symm)
    · exact False.elim (x.2 hxy)
    · exact Subtype.ext (Subtype.ext hxy)
  have htoM₁_φ : ∀ x : M₂.Dart, toM₁ (M₂.φ x) = M₁.φ (toM₁ x) := fun x ↦ by
    by_cases hx : x.1.1 = d'
    · have htx : toM₁ x = M₁.α d := by dsimp only [toM₁]; simp only [hx, ↓reduceIte]
      rw [htx]
      have hval : (M₂.φ x).1.1 = _ := deleteEdge_φ_val M₁ d x
      rw [hx, hφd'] at hval; simp only [↓reduceIte] at hval
      by_cases hfix : M₁.φ (M₁.α d) = M₁.α d
      · simp only [hfix, ↓reduceIte, hφd] at hval
        have hval' : (M₂.φ x).1.1 = d' := by simpa [hdd'] using hval
        dsimp only [toM₁]; rw [hval', hfix]; simp
      · simp only [hfix, ↓reduceIte] at hval
        have hne' : M₁.φ (M₁.α d) ≠ d' := fun h ↦
          M₁.α_no_fix d (M₁.φ.injective (h.trans hφd.symm))
        dsimp only [toM₁]; rw [hval]; simp only [hne', ↓reduceIte]
    · have htx : toM₁ x = x.1.1 := by dsimp only [toM₁]; simp only [hx, ↓reduceIte]
      rw [htx]
      have hne_d : M₁.φ x.1.1 ≠ d := fun h ↦ hx (M₁.φ.injective (h.trans hφd'.symm))
      by_cases hαx : M₁.φ x.1.1 = M₁.α d
      · have hval : (M₂.φ x).1.1 = d' :=
          hφd ▸ deleteEdge_φ_of_eq_ad M₁ d x hαx (hφd.symm ▸ hdd')
        dsimp only [toM₁]; rw [hval, hαx]; simp
      · have hval : (M₂.φ x).1.1 = M₁.φ x.1.1 := deleteEdge_φ_eq_of_ne M₁ d x hne_d hαx
        have hne' : M₁.φ x.1.1 ≠ d' := fun h ↦ x.1.2 (M₁.φ.injective (h.trans hφd.symm))
        dsimp only [toM₁]; rw [hval]; simp only [hne', ↓reduceIte]
  have htoM₁_sc : ∀ x y : M₂.Dart, M₂.φ.SameCycle x y ↔ M₁.φ.SameCycle (toM₁ x) (toM₁ y) := by
    intro x y
    have hpow : ∀ (k : ℕ) (z : M₂.Dart), toM₁ ((M₂.φ ^ k) z) = (M₁.φ ^ k) (toM₁ z) := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro z; rw [pow_succ', Equiv.Perm.mul_apply, htoM₁_φ, ih, pow_succ']; rfl
    rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]; constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hpow, hk]⟩
    · rintro ⟨k, hk⟩; exact ⟨k, htoM₁_inj (by rw [hpow, hk])⟩
  have htoM₁_lbl : ∀ x : M₂.Dart, lbl x.1.1 = lbl (toM₁ x) := fun x ↦ by
    dsimp only [toM₁]; split_ifs with h
    · rw [h, hbt, lbl_α]
    · rfl
  let dStart₂ : M₂.Dart := if h : bVal = M₁.α d then ⟨⟨d', hdd'⟩, hα⟩ else ⟨⟨bVal, hb_ne.1⟩, h⟩
  have hdStart₂_old : toM₁ dStart₂ = bVal := by
    by_cases h : bVal = M₁.α d
    · have hval : dStart₂.1.1 = d' := by dsimp only [dStart₂]; simp [h]
      dsimp only [toM₁]; rw [hval, h]; simp
    · have hval : dStart₂.1.1 = bVal := by dsimp only [dStart₂]; simp [h]
      dsimp only [toM₁]; rw [hval]; simp only [hb_ne.2, ↓reduceIte]
  have horb₂ := same_orbit_of_agree_fp M₁.φ M₂.φ toM₁ htoM₁_inj bVal dStart₂
    hdStart₂_old (fun _ _ ↦ htoM₁_φ _)
  have hbd₂ : rawFaceWord M₂ (fun x ↦ lbl x.1.1) dStart₂ = rawFaceWord M₁ lbl bVal :=
    List.ext_getElem (by rw [rawFaceWord_length, rawFaceWord_length, horb₂.2]) fun k h1 _ ↦ by
      rw [rawFaceWord_getElem, rawFaceWord_getElem, htoM₁_lbl, horb₂.1 k]
  exact ⟨toM₁, dStart₂, hiso₂, by rw [hdel.1, hconn₁], by rw [hdel.2, hdel.1, hconn₁]; norm_num,
    deleteEdge_card_dart M₁ d, htoM₁_inj, htoM₁_ne, htoM₁_φ, htoM₁_sc, htoM₁_lbl,
    hdStart₂_old, hbd₂⟩

/-- Exterior backtrack folding on `FreeProdDiagram R`: if `D.boundaryWord[i + 1] =
invLetter D.boundaryWord[i]` (`i + 1 < D.boundaryWord.length`) and `evalLetters D.boundaryWord ≠ 1`,
there exists `D'` with `Fintype.card D'.M.Dart < Fintype.card D.M.Dart`,
`D'.numRFaces ≤ D.numRFaces`, and `D'.boundaryWord = D.boundaryWord.take i ++
D.boundaryWord.drop (i + 2)`. -/
theorem exists_fold_exterior_backtrack_fp {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    {i : ℕ} (hi_w : i + 1 < D.boundaryWord.length)
    (hbt_w : D.boundaryWord[i + 1] = invLetter D.boundaryWord[i])
    (hne1 : evalLetters D.boundaryWord ≠ 1) :
    ∃ D' : FreeProdDiagram R, Fintype.card D'.M.Dart < Fintype.card D.M.Dart ∧
      D'.numRFaces ≤ D.numRFaces ∧
      D'.boundaryWord = D.boundaryWord.take i ++ D.boundaryWord.drop (i + 2) := by
  classical
  set L := cycleLen D.M.φ D.dStart
  have hi : i + 1 < L := by rwa [D.boundaryWord_length] at hi_w
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have hL2 : L = 2 := by omega
    have hi0 : i = 0 := by omega
    have hw_len : D.boundaryWord.length = 2 := by rw [D.boundaryWord_length]; exact hL2
    have hw_eq : D.boundaryWord = [D.boundaryWord[0]'(by omega), D.boundaryWord[1]'(by omega)] :=
      List.ext_getElem (by simp [hw_len]) fun k h1 _ ↦ by
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl <;> rfl
    have h10 : D.boundaryWord[1]'(by omega) = invLetter (D.boundaryWord[0]'(by omega)) := by
      have h0 := hbt_w; simp only [hi0, Nat.zero_add] at h0; exact h0
    exact hne1 (by rw [hw_eq, h10]; simp)
  set d := (D.M.φ ^ i) D.dStart
  set d' := D.M.φ d
  have hd'_pow : d' = (D.M.φ ^ (i + 1)) D.dStart := by rw [pow_succ', Equiv.Perm.mul_apply]
  have hd2_pow : D.M.φ d' = (D.M.φ ^ (i + 2)) D.dStart := by
    rw [pow_succ', Equiv.Perm.mul_apply, ← hd'_pow]
  have hbt : D.lbl d' = invLetter (D.lbl d) := by
    rw [D.boundaryWord_getElem (by rw [D.boundaryWord_length]; omega),
      D.boundaryWord_getElem (by rw [D.boundaryWord_length]; omega)] at hbt_w
    rwa [← hd'_pow] at hbt_w
  have hcl_d : cycleLen D.M.φ d = L := (cycleLen_of_sameCycle D.M.φ
    ((sameCycle_iff_exists_nat_pow D.M.φ D.dStart d).mpr ⟨i, rfl⟩)).symm
  have hdd' : d' ≠ d := cycleLen_minimal D.M.φ d (j := 1) Nat.zero_lt_one (by rw [hcl_d]; omega)
  have h2 : D.M.φ d' ≠ d := cycleLen_minimal D.M.φ d (j := 2) (by omega) (by rw [hcl_d]; omega)
  have hmem_d : faceOf D.M d = D.fExt := by rw [faceOf_pow_φ]; exact D.dStart_mem
  let bVal : D.M.Dart := if i = 0 then (D.M.φ ^ 2) D.dStart else D.dStart
  have hinj := pow_injOn_fin_cycleLen D.M.φ D.dStart
  have hne_pow : ∀ a b : ℕ, a < L → b < L → a ≠ b →
      (D.M.φ ^ a) D.dStart ≠ (D.M.φ ^ b) D.dStart :=
    fun a b ha hb hab h ↦ hab (congrArg Fin.val (@hinj ⟨a, ha⟩ ⟨b, hb⟩ h))
  have hb_ne : bVal ≠ d ∧ bVal ≠ d' := by
    dsimp only [bVal]; rw [hd'_pow]; split_ifs with hi0
    · subst hi0; exact ⟨hne_pow 2 0 (by omega) (by omega) (by omega),
        hne_pow 2 1 (by omega) (by omega) (by omega)⟩
    · exact ⟨hne_pow 0 i (by omega) (by omega) (by omega),
        hne_pow 0 (i + 1) (by omega) (by omega) (by omega)⟩
  have hb_mem : faceOf D.M bVal = D.fExt := by
    dsimp only [bVal]; split_ifs
    · rw [faceOf_pow_φ]; exact D.dStart_mem
    · exact D.dStart_mem
  by_cases hα : d' = D.M.α d
  · have hσd : D.M.σ d ≠ d := fun h ↦ h2 (by rw [hα, CombMap.φ_apply, D.M.α_involution, h])
    have hcore := deleteSpur_core_fp D.M D.hiso D.hconn D.hpl d hα hσd
    let M' := (D.M.deleteEdge d).dropIso
    let b₀ : M'.Dart := ⟨⟨bVal, hb_ne.1⟩, fun h ↦ hb_ne.2 (h.trans hα.symm)⟩
    have hne_ext : ∀ x : M'.Dart, faceOf M' x ≠ faceOf M' b₀ → faceOf D.M x.1.1 ≠ D.fExt :=
      fun x hx heq ↦ hx (Quotient.sound ((hcore.2.2.2.2.2.2 x b₀).mpr
        ((faceOf_eq_iff D.M x.1.1 bVal).mp (heq.trans hb_mem.symm))))
    obtain ⟨D', hcard', hbd', hnum'⟩ := lift_diagram_of_toOld D M' hcore.1 hcore.2.1 hcore.2.2.1 b₀
      (fun x ↦ D.lbl x.1.1) (fun x ↦ D.lbl_α x.1.1) (fun x ↦ x.1.1)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
      (fun x hx ↦ ⟨by
        have hne_d : D.M.φ x.1.1 ≠ d := fun h ↦
          hne_ext x hx ((faceOf_φ D.M x.1.1).symm.trans (by rw [h, hmem_d]))
        rw [hcore.2.2.2.2.2.1 x]; simp only [hne_d, ↓reduceIte], rfl⟩)
      (fun x y _ _ ↦ hcore.2.2.2.2.2.2 x y) hne_ext
    have hα_pow : D.M.φ (D.M.α d) = (D.M.φ ^ (i + 2)) D.dStart := by rw [← hα, hd2_pow]
    have hsk := skipTwo_orbit_fp D.M.φ M'.φ (fun x : M'.Dart ↦ x.1.1)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) D.dStart hi hL3
      (fun x _ _ ↦ by rw [hcore.2.2.2.2.2.1 x, hα_pow]) b₀ rfl
    have hbd : rawFaceWord M' (fun x ↦ D.lbl x.1.1) b₀ =
        D.boundaryWord.take i ++ D.boundaryWord.drop (i + 2) :=
      rawFaceWord_eq_take_drop_of_skipTwo D.lbl M'.φ (fun x : M'.Dart ↦ x.1.1) D.dStart b₀ hi
        hsk.1 hsk.2.1 hsk.2.2
    have hcard : Fintype.card M'.Dart < Fintype.card D.M.Dart := by
      have h : Fintype.card M'.Dart + 2 = Fintype.card D.M.Dart := hcore.2.2.2.1
      omega
    exact ⟨D', hcard'.symm ▸ hcard, hnum', hbd'.trans hbd⟩
  · have hsw := swapBacktrack_core_fp D.M d hdd' h2
    let M₁ := D.M.swapSigma d (D.M.φ d')
    by_cases hσ : D.M.σ.SameCycle d (D.M.φ d')
    · have hscφ : D.M.φ.SameCycle d (D.M.φ d') :=
        (sameCycle_iff_exists_nat_pow D.M.φ d (D.M.φ d')).mpr
          ⟨2, by rw [pow_succ', pow_one, Equiv.Perm.mul_apply]⟩
      have h2c := D.M.swapSigma_two_comps D.hiso D.hconn D.hpl hσ hscφ (Ne.symm h2)
      have hrc := M₁.restrictComp_eulerChar_of_two_comps D.hiso h2c.1 h2c.2.1 h2c.2.2
      let C₂ := M₁.restrictComp (D.M.φ d')
      have hsep' : ¬ M₁.compSetoid.r d (D.M.φ d') := h2c.2.2
      have hcard_lt : Fintype.card C₂.Dart < Fintype.card D.M.Dart :=
        card_lt_of_inj_not_surj_fp Subtype.val Subtype.val_injective d
          (fun x hx ↦ hsep' (hx ▸ x.2))
      have hsc_dd' : M₁.φ.SameCycle d d' :=
        (sameCycle_iff_exists_nat_pow M₁.φ d d').mpr ⟨1, by rw [pow_one]; exact hsw.1⟩
      have hx_ne : ∀ x : C₂.Dart, x.1 ≠ d ∧ x.1 ≠ d' := fun x ↦
        ⟨fun h ↦ hsep' (by have hx2 : M₁.compSetoid.r x.1 (D.M.φ d') := x.2; rwa [h] at hx2),
         fun h ↦ hsep' (Relation.EqvGen.trans _ _ _ (comp_of_sameCycle_φ M₁ hsc_dd')
           (by have hx2 : M₁.compSetoid.r x.1 (D.M.φ d') := x.2; rwa [h] at hx2))⟩
      have hb_in : M₁.compSetoid.r bVal (D.M.φ d') := comp_of_sameCycle_φ M₁
        ((hsw.2.2.2.2 bVal (D.M.φ d') hb_ne.1 hb_ne.2 h2
          (fun h ↦ hdd' (D.M.φ.injective h))).mpr
          ((faceOf_eq_iff D.M bVal (D.M.φ d')).mp
            (hb_mem.trans (by rw [faceOf_φ, faceOf_φ, hmem_d]))))
      let b₀ : C₂.Dart := ⟨bVal, hb_in⟩
      have hne_ext : ∀ x : C₂.Dart, faceOf C₂ x ≠ faceOf C₂ b₀ → faceOf D.M x.1 ≠ D.fExt :=
        fun x hx heq ↦ hx (Quotient.sound ((M₁.restrictComp_φ_sameCycle _ x b₀).mpr
          ((hsw.2.2.2.2 x.1 bVal (hx_ne x).1 (hx_ne x).2 hb_ne.1 hb_ne.2).mpr
            ((faceOf_eq_iff D.M x.1 bVal).mp (heq.trans hb_mem.symm)))))
      obtain ⟨D', hcard', hbd', hnum'⟩ := lift_diagram_of_toOld D C₂ (M₁.restrictComp_isEmpty_iso _)
        (M₁.restrictComp_numComps _) hrc.2.1 b₀ (fun x ↦ D.lbl x.1) (fun x ↦ D.lbl_α x.1)
        Subtype.val Subtype.val_injective
        (fun x hx ↦ ⟨by
          have hne_d : D.M.φ x.1 ≠ d := fun h ↦
            hne_ext x hx ((faceOf_φ D.M x.1).symm.trans (by rw [h, hmem_d]))
          have hstep := hsw.2.2.1 x.1 (hx_ne x).1 (hx_ne x).2
          simp only [hne_d, ↓reduceIte] at hstep; exact hstep, rfl⟩)
        (fun x y _ _ ↦ (M₁.restrictComp_φ_sameCycle _ x y).trans
          (hsw.2.2.2.2 x.1 y.1 (hx_ne x).1 (hx_ne x).2 (hx_ne y).1 (hx_ne y).2))
        hne_ext
      have hsk := skipTwo_orbit_fp D.M.φ C₂.φ Subtype.val Subtype.val_injective D.dStart hi hL3
        (fun x h1 h2 ↦ by
          have hst : (C₂.φ x).1 = if D.M.φ x.1 = d then D.M.φ d' else D.M.φ x.1 :=
            hsw.2.2.1 x.1 h1 (fun heq ↦ h2 (heq.trans hd'_pow))
          exact hst.trans (if_congr Iff.rfl hd2_pow rfl)) b₀ rfl
      have hbd : rawFaceWord C₂ (fun x ↦ D.lbl x.1) b₀ =
          D.boundaryWord.take i ++ D.boundaryWord.drop (i + 2) :=
        rawFaceWord_eq_take_drop_of_skipTwo D.lbl C₂.φ Subtype.val D.dStart b₀ hi
          hsk.1 hsk.2.1 hsk.2.2
      exact ⟨D', hcard'.symm ▸ hcard_lt, hnum', hbd'.trans hbd⟩
    · have hconn_sw := swapBacktrack_connected_fp D.M D.hiso D.hconn D.hpl d h2 hσ
      let M₂ := M₁.deleteEdge d
      obtain ⟨toM₁, dStart₂, hiso₂, hconn₂, hpl₂, hcard₂, htoM₁_inj, htoM₁_ne, htoM₁_φ, htoM₁_sc,
        htoM₁_lbl, hdStart₂_old, hbd₂⟩ :=
        collapseBigon_fp M₁ hconn_sw.1 hconn_sw.2.1 hconn_sw.2.2 d d' hsw.1 hsw.2.1 hdd' hα
          bVal hb_ne D.lbl D.lbl_α hbt
      have hne_ext : ∀ x : M₂.Dart, faceOf M₂ x ≠ faceOf M₂ dStart₂ →
          faceOf D.M (toM₁ x) ≠ D.fExt := fun x hx heq ↦ hx (Quotient.sound
        ((htoM₁_sc x dStart₂).mpr (by
          rw [hdStart₂_old]
          exact (hsw.2.2.2.2 (toM₁ x) bVal (htoM₁_ne x).1 (htoM₁_ne x).2 hb_ne.1 hb_ne.2).mpr
            ((faceOf_eq_iff D.M _ _).mp (heq.trans hb_mem.symm)))))
      obtain ⟨D', hcard', hbd', hnum'⟩ := lift_diagram_of_toOld D M₂ hiso₂ hconn₂ hpl₂ dStart₂
        (fun x ↦ D.lbl x.1.1) (fun x ↦ D.lbl_α x.1.1) toM₁ htoM₁_inj
        (fun x hx ↦ ⟨(htoM₁_φ x).trans (by
          have hne_d : D.M.φ (toM₁ x) ≠ d := fun h ↦
            hne_ext x hx ((faceOf_φ D.M (toM₁ x)).symm.trans (by rw [h, hmem_d]))
          have hstep := hsw.2.2.1 (toM₁ x) (htoM₁_ne x).1 (htoM₁_ne x).2
          simp only [hne_d, ↓reduceIte] at hstep; exact hstep), htoM₁_lbl x⟩)
        (fun x y _ _ ↦ (htoM₁_sc x y).trans
          (hsw.2.2.2.2 (toM₁ x) (toM₁ y) (htoM₁_ne x).1 (htoM₁_ne x).2
            (htoM₁_ne y).1 (htoM₁_ne y).2))
        hne_ext
      have hsk := skipTwo_orbit_fp D.M.φ M₁.φ id Function.injective_id D.dStart hi hL3
        (fun x h1 h2 ↦ (hsw.2.2.1 x h1 (fun heq ↦ h2 (heq.trans hd'_pow))).trans
          (by rw [hd2_pow]; rfl)) bVal rfl
      have hbd₁ : rawFaceWord M₁ D.lbl bVal =
          D.boundaryWord.take i ++ D.boundaryWord.drop (i + 2) :=
        rawFaceWord_eq_take_drop_of_skipTwo D.lbl M₁.φ id D.dStart bVal hi hsk.1 hsk.2.1 hsk.2.2
      have hcard_lt : Fintype.card M₂.Dart < Fintype.card D.M.Dart := by
        have hc : Fintype.card M₂.Dart + 2 = Fintype.card M₁.Dart := hcard₂
        change Fintype.card M₂.Dart < Fintype.card M₁.Dart; omega
      exact ⟨D', hcard'.symm ▸ hcard_lt, hnum', hbd'.trans (hbd₂.trans hbd₁)⟩

/-- Exterior step reduction preserving `evalLetters` on the nose: if
`evalLetters D.boundaryWord ≠ 1` and `¬ IsReducedLetters D.boundaryWord`, then there exists `D'`
with `D'.numRFaces ≤ D.numRFaces`, `D'.boundaryWord.length < D.boundaryWord.length`, and
`evalLetters D'.boundaryWord = evalLetters D.boundaryWord`. -/
theorem exists_step_reduce_exterior_exact {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    (hne1 : evalLetters D.boundaryWord ≠ 1)
    (hnot : ¬ IsReducedLetters D.boundaryWord) :
    ∃ D' : FreeProdDiagram R, D'.numRFaces ≤ D.numRFaces ∧
      D'.boundaryWord.length < D.boundaryWord.length ∧
      evalLetters D'.boundaryWord = evalLetters D.boundaryWord := by
  classical
  set B := D.boundaryWord
  rw [isReducedLetters_def] at hnot; push Not at hnot
  rcases hnot with ⟨i, hi, hpair⟩
  let k := i + 2
  let D_rot := D.rotateStart ((D.M.φ ^ k) D.dStart) (by rw [faceOf_pow_φ]; exact D.dStart_mem)
  have hB_rot : D_rot.boundaryWord = rotList k B := D.rotateStart_pow_boundaryWord k
  have hlen_rot : D_rot.boundaryWord.length = B.length := by rw [hB_rot, rotList_length]
  obtain ⟨c₀, hc₀⟩ := evalLetters_rotList k B
  have hne1_rot : evalLetters D_rot.boundaryWord ≠ 1 := by
    rw [hB_rot, hc₀]; intro h
    exact hne1 (by
      have := congrArg (fun x ↦ c₀⁻¹ * x * c₀) h
      simpa [mul_assoc] using this)
  let a := D_rot.boundaryWord[B.length - 2]'(by omega)
  let b := D_rot.boundaryWord[B.length - 1]'(by omega)
  have ha_eq : a = B[i] := by
    dsimp only [a]; simp only [hB_rot]
    rw [rotList_getElem]
    have hm : (k + (B.length - 2)) % B.length = i := by
      rw [show k + (B.length - 2) = i + B.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [hm]
  have hb_eq : b = B[i + 1] := by
    dsimp only [b]; simp only [hB_rot]
    rw [rotList_getElem]
    have hm : (k + (B.length - 1)) % B.length = i + 1 := by
      rw [show k + (B.length - 1) = (i + 1) + B.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [hm]
  have hab_fst : a.1 = b.1 := by rw [ha_eq, hb_eq]; exact hpair
  by_cases hcancel : b = invLetter a
  · obtain ⟨D', _, hnum', hbd'⟩ := exists_fold_exterior_backtrack_fp D (i := i) hi
      (by rw [← ha_eq, ← hb_eq]; exact hcancel) hne1
    refine ⟨D', hnum', ?_, ?_⟩
    · rw [hbd', List.length_append, List.length_take_of_le (by change i ≤ B.length; omega),
        List.length_drop]
      change i + (B.length - (i + 2)) < B.length; omega
    · rw [hbd']; exact evalLetters_take_drop_cancel hi (by rw [← ha_eq, ← hb_eq]; exact hcancel)
  · rcases ha_let : a with ⟨j, ⟨g, hg⟩⟩
    rcases hb_let : b with ⟨j', ⟨h, hh⟩⟩
    rw [ha_let, hb_let] at hab_fst; dsimp only at hab_fst; subst hab_fst
    have hgh : g * h ≠ 1 := fun heq ↦ hcancel (by
      rw [ha_let, hb_let]
      have hh_eq : h = g⁻¹ := eq_inv_of_mul_eq_one_right heq
      subst hh_eq; rfl)
    let T := FreeProdDiagram.singleFactorTriangle (R := R) hg hh hgh
    let W := D_rot.wedge T
    have hW_num : W.numRFaces ≤ D.numRFaces := by
      have h1 := D_rot.wedge_numRFaces_le T
      rw [FreeProdDiagram.singleFactorTriangle_numRFaces, add_zero] at h1
      exact h1
    let aL : Letter H := ⟨j, ⟨g, hg⟩⟩
    let bL : Letter H := ⟨j, ⟨h, hh⟩⟩
    let cL : Letter H := ⟨j, ⟨g * h, hgh⟩⟩
    set P := D_rot.boundaryWord.take (B.length - 2)
    have hlen_pre : P.length = B.length - 2 := by rw [List.length_take, hlen_rot]; omega
    have hsplit_rot : D_rot.boundaryWord = P ++ [aL, bL] := by
      have h1 := List.take_append_drop (B.length - 2) D_rot.boundaryWord
      have h2 : D_rot.boundaryWord.drop (B.length - 2) = [aL, bL] := by
        rw [List.drop_eq_getElem_cons (by omega),
          show B.length - 2 + 1 = B.length - 1 by omega,
          List.drop_eq_getElem_cons (by omega),
          show B.length - 1 + 1 = D_rot.boundaryWord.length by omega, List.drop_length]
        change [a, b] = [aL, bL]; rw [ha_let, hb_let]
      rw [h2] at h1; exact h1.symm
    have hW_bd : W.boundaryWord = P ++ [aL, bL, invLetter bL, invLetter aL, cL] := by
      rw [D_rot.wedge_boundaryWord, hsplit_rot, FreeProdDiagram.singleFactorTriangle_boundaryWord,
        List.append_assoc]; rfl
    have hW_ev : evalLetters W.boundaryWord = evalLetters D_rot.boundaryWord := by
      rw [D_rot.wedge_boundaryWord, evalLetters_append,
        FreeProdDiagram.singleFactorTriangle_boundaryWord]
      have hT1 : evalLetters [invLetter bL, invLetter aL, cL] = 1 := by
        dsimp only [aL, bL, cL]
        rw [evalLetters_cons, evalLetters_cons, evalLetters_singleton,
          evalLetter_invLetter, evalLetter_invLetter, evalLetter_def, evalLetter_def,
          evalLetter_def, map_mul]
        group
      rw [hT1, mul_one]
    have hW_len : W.boundaryWord.length = B.length + 3 := by
      rw [hW_bd, List.length_append, hlen_pre]; simp; omega
    have hbt1 : W.boundaryWord[B.length]'(by omega) =
        invLetter (W.boundaryWord[B.length - 1]'(by omega)) := by
      simp only [hW_bd]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp [hlen_pre, show B.length - (B.length - 2) = 2 by omega,
        show B.length - 1 - (B.length - 2) = 1 by omega]
    obtain ⟨D₁, _, hnum₁, hbd₁⟩ := exists_fold_exterior_backtrack_fp W
      (i := B.length - 1) (by omega)
      (by simp only [show B.length - 1 + 1 = B.length by omega]; exact hbt1) (hW_ev ▸ hne1_rot)
    have hD₁_bd : D₁.boundaryWord = P ++ [aL, invLetter aL, cL] := by
      rw [hbd₁, hW_bd]
      have htk : (P ++ [aL, bL, invLetter bL, invLetter aL, cL]).take (B.length - 1) =
          P ++ [aL] := by
        rw [show B.length - 1 = P.length + 1 by omega, List.take_append]; simp
      have hdp : (P ++ [aL, bL, invLetter bL, invLetter aL, cL]).drop (B.length - 1 + 2) =
          [invLetter aL, cL] := by
        rw [show B.length - 1 + 2 = P.length + 3 by omega, List.drop_append]; simp
      rw [htk, hdp, List.append_assoc]; rfl
    have hD₁_ev : evalLetters D₁.boundaryWord = evalLetters D_rot.boundaryWord := by
      rw [hD₁_bd, hsplit_rot, evalLetters_append, evalLetters_append]
      congr 1
      dsimp only [aL, bL, cL]
      rw [evalLetters_cons, evalLetters_cons, evalLetters_singleton, evalLetters_cons,
        evalLetters_singleton, evalLetter_invLetter, evalLetter_def, evalLetter_def,
        evalLetter_def, map_mul]
      group
    have hD₁_len : D₁.boundaryWord.length = B.length + 1 := by
      rw [hD₁_bd, List.length_append, hlen_pre]; simp; omega
    have hbt2 : D₁.boundaryWord[B.length - 1]'(by omega) =
        invLetter (D₁.boundaryWord[B.length - 2]'(by omega)) := by
      simp only [hD₁_bd]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp [hlen_pre, show B.length - 1 - (B.length - 2) = 1 by omega]
    obtain ⟨D₂, _, hnum₂, hbd₂⟩ := exists_fold_exterior_backtrack_fp D₁
      (i := B.length - 2) (by omega)
      (by simp only [show B.length - 2 + 1 = B.length - 1 by omega]; exact hbt2) (hD₁_ev ▸ hne1_rot)
    have hD₂_bd : D₂.boundaryWord = P ++ [cL] := by
      rw [hbd₂, hD₁_bd]
      have htk : (P ++ [aL, invLetter aL, cL]).take (B.length - 2) = P := by
        rw [← hlen_pre, List.take_left]
      have hdp : (P ++ [aL, invLetter aL, cL]).drop (B.length - 2 + 2) = [cL] := by
        rw [show B.length - 2 + 2 = P.length + 2 by omega, List.drop_append]; simp
      rw [htk, hdp]
    have htake_rot : P = B.drop (i + 2) ++ B.take i := by
      dsimp only [P]; rw [hB_rot, rotList]
      by_cases hlt : i + 2 < B.length
      · rw [Nat.mod_eq_of_lt (show k < B.length by omega)]
        have hlen_d : (B.drop k).length = B.length - (i + 2) := by simp [k]
        rw [show B.length - 2 = (B.drop k).length + i by omega, List.take_append,
          List.take_of_length_le (by omega), List.take_take, Nat.min_eq_left (by omega)]
        simp [k]
      · have hk_eq : k = B.length := by omega
        rw [hk_eq, Nat.mod_self, List.drop_zero, List.take_zero, List.append_nil,
          show i + 2 = B.length by omega, List.drop_length, List.nil_append,
          show B.length - 2 = i by omega]
    let back := B.length - (i + 2)
    let D₃ := D₂.rotateStart ((D₂.M.φ ^ back) D₂.dStart)
      (by rw [faceOf_pow_φ]; exact D₂.dStart_mem)
    have hD₃_bd : D₃.boundaryWord = B.take i ++ [cL] ++ B.drop (i + 2) := by
      rw [D₂.rotateStart_pow_boundaryWord back, hD₂_bd, htake_rot]
      set U := B.drop (i + 2)
      set V := B.take i
      have hU_len : U.length = B.length - (i + 2) := by simp [U]
      have hV_len : V.length = i := by rw [List.length_take]; omega
      have htot : (U ++ V ++ [cL]).length = B.length - 1 := by
        simp [hU_len, hV_len]; omega
      have hmod : back % (U ++ V ++ [cL]).length = U.length := by
        rw [htot, Nat.mod_eq_of_lt (by omega)]; exact hU_len.symm
      rw [rotList, hmod, List.append_assoc, List.drop_left, List.take_left, List.append_assoc]
    have hB_split : B = B.take i ++ [aL, bL] ++ B.drop (i + 2) := by
      have h1 := List.take_append_drop i B
      have h2 : B.drop i = aL :: bL :: B.drop (i + 2) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi]
        rw [← ha_eq, ← hb_eq, ha_let, hb_let]
      rw [h2] at h1; simpa [List.append_assoc] using h1.symm
    have hD₃_ev : evalLetters D₃.boundaryWord = evalLetters B := by
      conv_rhs => rw [hB_split]
      rw [hD₃_bd, evalLetters_append, evalLetters_append, evalLetters_append, evalLetters_append]
      congr 2
      simp only [evalLetters_cons, evalLetters_nil, mul_one, evalLetter_def, aL, bL, cL, map_mul]
    refine ⟨D₃, hnum₂.trans (hnum₁.trans hW_num), ?_, hD₃_ev⟩
    rw [hD₃_bd]; simp [List.length_take, List.length_drop]; omega

/-- **Exact Free-Product van Kampen Diagram Theorem**: if `IsSymmetrized R`, every `r ∈ R`
satisfies `2 ≤ wordLen r`, and `IsProdConj R m w` for a non-identity element `w : CoprodI H`, then
there exists a `FreeProdDiagram R` with `D.numRFaces ≤ m` and exact reduced boundary word
`D.boundaryWord = wordToLetters (toWord w)`. -/
theorem exists_exact_freeProdDiagram_of_isProdConj {R : Set (CoprodI H)} (hsym : IsSymmetrized R)
    (hlen : ∀ r ∈ R, 2 ≤ wordLen r) {m : ℕ} {w : CoprodI H}
    (hm : IsProdConj R m w) (hw1 : w ≠ 1) :
    ∃ D : FreeProdDiagram R, D.numRFaces ≤ m ∧ D.boundaryWord = wordToLetters (toWord w) := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact False.elim (hw1 hm.eq_one_of_zero)
    · exact hpos
  obtain ⟨D₀, hnum₀, hev₀⟩ := exists_freeProdDiagram_of_isProdConj hsym hlen hm hm1
  suffices hred : ∀ (n : ℕ) (D : FreeProdDiagram R), D.boundaryWord.length = n →
      D.numRFaces ≤ m → evalLetters D.boundaryWord = w →
      ∃ D' : FreeProdDiagram R, D'.numRFaces ≤ m ∧ D'.boundaryWord = wordToLetters (toWord w) from
    hred D₀.boundaryWord.length D₀ rfl hnum₀ hev₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hlenD hnumD hevD
    by_cases hred_B : IsReducedLetters D.boundaryWord
    · refine ⟨D, hnumD, ?_⟩
      rw [← hevD, wordToLetters_toWord_evalLetters hred_B]
    · obtain ⟨D', hnum', hlt', hev'⟩ := exists_step_reduce_exterior_exact D (hevD ▸ hw1) hred_B
      exact ih D'.boundaryWord.length (hlenD ▸ hlt') D' rfl (hnum'.trans hnumD) (hev'.trans hevD)

end BoundaryReduce

end Monoid.CoprodI
